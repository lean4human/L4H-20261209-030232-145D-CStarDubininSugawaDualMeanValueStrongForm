import Target
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem krishnaCircleNoSquareRoot (w : C(Circle, ℂ)) :
    ¬ ∀ u : Circle, w u ^ 2 = (u : ℂ) := by
  intro hw
  let f : Circle → ℂ := fun u => w (u ^ 2)
  have hf : Continuous f := w.continuous.comp (continuous_id.pow 2)
  have hsq : Set.EqOn (f ^ 2) (((↑) : Circle → ℂ) ^ 2) Set.univ := by
    intro u _
    exact (hw (u ^ 2)).trans (Circle.coe_pow u 2)
  have heven : f (-1) = f 1 := by
    simp [f]
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn
      continuous_subtype_val.continuousOn hsq (fun {u} _ => Circle.coe_ne_zero u) with h | h
  · have hpos := h (Set.mem_univ (1 : Circle))
    have hneg := h (Set.mem_univ (-1 : Circle))
    rw [hpos, hneg] at heven
    norm_num at heven
  · have hpos := h (Set.mem_univ (1 : Circle))
    have hneg := h (Set.mem_univ (-1 : Circle))
    rw [hpos, hneg] at heven
    change -↑(-1 : Circle) = -(↑(1 : Circle) : ℂ) at heven
    norm_num at heven

private noncomputable def krishnaCircleRoots.{u} (d : ℂ) :
    Fin 3 → C(ULift.{u} Circle, ℂ) :=
  let coordinate : C(ULift.{u} Circle, ℂ) :=
    ⟨fun t => (t.down : ℂ), continuous_subtype_val.comp continuous_uliftDown⟩
  let constMap := ContinuousMap.const (ULift.{u} Circle)
  ![coordinate + 1, constMap (1 / 2) * (constMap d * (coordinate - 1) - (coordinate + 1)),
    constMap (1 / 2) * (-constMap d * (coordinate - 1) - (coordinate + 1))]

private theorem krishnaCircleDerivative (d : ℂ) (hd : d ^ 2 = -3)
    (w : C(ULift Circle, ℂ)) (t : ULift Circle) :
    krishnaDualDerivative (krishnaCircleRoots d) w t = 3 * (w t ^ 2 - (t.down : ℂ)) := by
  simp [krishnaDualDerivative, krishnaFactorProduct, krishnaCircleRoots, Fin.sum_univ_succ,
    List.ofFn_succ, List.eraseIdx, List.foldl]
  linear_combination -((t.down : ℂ) - 1) ^ 2 / 4 * hd

theorem wishpool_disproof.{u_1} : ¬ wishpool_target_prop.{u_1} := by
  intro conjecture
  let d : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
  have hd : d ^ 2 = -3 := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp [d, mul_pow, hs, Complex.I_sq]
  have hz : krishnaDualDerivative (krishnaCircleRoots.{u_1} d) 0 ≠ 0 := by
    intro h
    have h₁ := congrArg (fun g : C(ULift.{u_1} Circle, ℂ) => g (ULift.up 1)) h
    rw [krishnaCircleDerivative d hd] at h₁
    norm_num at h₁
  obtain ⟨w, hw, _⟩ := conjecture C(ULift.{u_1} Circle, ℂ) 3 (by decide) (krishnaCircleRoots d) 0 hz
  apply krishnaCircleNoSquareRoot (w.comp ⟨ULift.up, continuous_uliftUp⟩)
  intro u
  have hu := congrArg (fun g : C(ULift.{u_1} Circle, ℂ) => g (ULift.up u)) hw
  rw [krishnaCircleDerivative d hd] at hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (by norm_num))
