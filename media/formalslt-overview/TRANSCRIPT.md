# FormalSLT overview transcript

The film is silent and carries its text on screen. This transcript gives the
same content for search and screen readers. Times are minutes and seconds.

## 00:00 · A 95% bound is built for one look

A textbook 95% confidence bound on a model's error is replayed on 2,000 data
streams. The bound is the observed error plus 1.645 standard errors, the
normal approximation, for one forecasting model on rows resampled from UCI
occupancy predictions. Two curves grow with the number of observations seen,
from 256 to 4,096. The share of streams where the bound is wrong at the
current look ends at 6%. The share where it has been wrong at some look so
far climbs to 35%. Read once at n = 4,096, the bound is wrong on 117 streams.
Read at every n from 256, it is wrong at least once on 695 streams.

## 00:09 · One bound. Every sample size.

After every observation the better of two forecasting models is picked. With
probability at least 95%, the true error of the pick stays under the bound at
every n at once. A curve shows the bound on one stream of 4,096 rows. It
falls as n grows and reaches 0.097 at n = 4,096, above the true error of
0.061. On the same 2,000 streams, at every n from 2 to 4,096, the bound is
wrong on 0. The curve is the theorem's formula evaluated in floating point
with delta = 0.05. The formula is the right-hand side of
`exists_generalInfiniteEmpiricalBernstein_event`.

## 00:21 · The guarantee is a theorem. Lean 4 checked the proof.

The screen shows the Lean statement from
`FormalSLT/PACBayes/GeneralObservationInfiniteEmpiricalBernsteinStitch.lean`
with six readings beside it. The data may have any distribution. There is one
bad event, of probability at most delta. Outside it the inequality holds at
every n of at least 2 and for every posterior: the true error is below the
bound from the chart. The axiom report follows. The theorem depends on
`propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms.

## 00:33 · FormalSLT

Statistical learning theory, checked in Lean 4. 8,813 theorems and lemmas at
commit `c1f9fe5`. github.com/Robby955/FormalSLT

## What is proved and what is computed

The inequality on screen is a Lean theorem, for every sample size of at least
2 and every posterior. The percentages, the counts and both charts are
computed by `extract_facts.py` from the replay benchmark and the tracked
occupancy predictions at one commit, with fixed seeds, and are recorded in
`facts.json`. They are measurements on 2,000 simulated streams.
