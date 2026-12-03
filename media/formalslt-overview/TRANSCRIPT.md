# FormalSLT overview transcript

The film is silent and carries its text on screen. This transcript gives the
same content for search and screen readers. Times are minutes and seconds.

## 00:00 · FormalSLT

Mathematical proofs about machine learning, checked step by step by a
computer. An open-source library written in Lean 4.

## 00:06 · A model's promise is only as good as its proof

Three cards appear in a row. A promise, "This model is wrong at most 10% of
the time," rests on a mathematical theorem, which rests on a long proof on
paper. Few people check every line. If one step of that proof is wrong, the
promise has nothing behind it.

## 00:14 · FormalSLT has a computer check the proof

The third card changes: the proof is written in Lean, and every step is
machine-checked. Lean accepts a proof only when every single step follows.
FormalSLT is a growing library of proofs checked this way.

## 00:20 · One example: watching a model as data arrives

Two forecasting models are scored on each new data point, and the better one
is picked every time. FormalSLT proves a ceiling that the picked model's real
error stays under, at every step at once. A chart draws the ceiling on one
stream as the data points grow to 4,096. It ends at 0.097, above the real
error of 0.061. The usual 95% method, rechecked at every step, is wrong at
some step on 35% of 2,000 replays, which is 695 of them. The ceiling proved in
FormalSLT is wrong on 0 of 2,000. The ceiling is the right-hand side of the
theorem `exists_generalInfiniteEmpiricalBernstein_event`, checked by Lean 4.

## 00:32 · The goal: learning guarantees anyone can verify

One checked foundation for the mathematics of learning, where results can be
combined, reused and extended. 8,813 checked theorems so far, on
generalization, model selection, monitoring over time and dependent data.
Open source under the MIT license. Built on Lean 4 and Mathlib.
github.com/Robby955/FormalSLT

## What is proved and what is computed

The ceiling's inequality is a Lean theorem, for every sample size of at least
2. The chart and the counts are computed by `extract_facts.py` from the replay
benchmark and the tracked occupancy predictions at commit `c1f9fe5`, with
fixed seeds, and are recorded in `facts.json`. They are measurements on 2,000
simulated streams. The usual method is the observed error plus 1.645 standard
errors, read at every step from the 256th. The promise on the first card is
an illustration of what such a promise looks like.
