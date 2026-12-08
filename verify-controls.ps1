# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [scriptblock] $RunLean,
    [Parameter(Mandatory)] [string] $OutputDirectory
)
$ErrorActionPreference = 'Stop'
$template = @'
import Spider.Graph
open Spider
example (F : List (VertexSet @ARMS@)) (h : F.Nodup)
    (hi : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = @RANK@)
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) :
    F.length ≤ (vertexStar @RANK@ (.leaf (0 : Fin @ARMS@))).length :=
  graph_holroydTalbot (by decide) (by decide) (by decide) F h hi hm 0
'@
foreach ($case in @(
    @{Name='RankOne'; Arms=1; Rank=1; ShouldPass=$true},
    @{Name='OddBoundary'; Arms=5; Rank=3; ShouldPass=$true},
    @{Name='EvenBoundary'; Arms=6; Rank=3; ShouldPass=$true},
    @{Name='BeyondBound'; Arms=4; Rank=3; ShouldPass=$false}
)) {
    $file = Join-Path $OutputDirectory ($case.Name + '.lean')
    $template.Replace('@ARMS@', [string]$case.Arms).Replace('@RANK@', [string]$case.Rank) |
        Set-Content -LiteralPath $file -Encoding utf8NoBOM
    $result = & $RunLean $file
    $log = $result.Output + [Environment]::NewLine + $result.Error
    if ($case.ShouldPass) {
        if ($result.ExitCode -ne 0 -or $log -match '(?im)\bwarning:') {
            throw "Positive control $($case.Name) failed: $log"
        }
        Write-Output "Positive control accepted (m=$($case.Arms), r=$($case.Rank))."
    } else {
        $errors = [regex]::Matches($log, '(?im)\berror:')
        if ($result.ExitCode -eq 0 -or $errors.Count -ne 1 -or $log -notmatch "decide[\s\S]*is false") {
            throw "Negative control did not reject exactly the false rank proof: $log"
        }
        Write-Output "Negative Lean control rejected (m=$($case.Arms), r=$($case.Rank))."
    }
}

