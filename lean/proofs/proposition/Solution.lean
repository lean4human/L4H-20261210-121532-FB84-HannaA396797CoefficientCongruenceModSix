-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix
  (generatingSeries generating_unique hanna_conjecture)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro A h0 hA n hn
  have hEq : A = X + iterate A 3 * iterate A 4 := by
    simpa only [A396797.iterate, iterate] using hA
  rw [generating_unique h0 hEq]
  simpa only [generatingSeries, coeff_mk] using hanna_conjecture n hn
