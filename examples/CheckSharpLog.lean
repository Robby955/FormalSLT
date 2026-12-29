/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.SharpLog

open FormalSLT.Applications.SharpLog

#check logBound_sound
#print axioms logBound_sound
#check logBound_le_legacy
#print axioms logBound_le_legacy
#check logBound_le_log_add
#print axioms logBound_le_log_add

-- Exact checks at a dyadic boundary, on either side, and below one.
#guard logBound 1 == 0
#guard logBound 2 == 6931471808 / 10000000000
#guard logBound (19999 / 10000) < 693098 / 1000000
#guard logBound (20001 / 10000) < 693198 / 1000000
#guard logBound (1 / 2) < -693147 / 1000000
#guard logBound 3 < 1098613 / 1000000
