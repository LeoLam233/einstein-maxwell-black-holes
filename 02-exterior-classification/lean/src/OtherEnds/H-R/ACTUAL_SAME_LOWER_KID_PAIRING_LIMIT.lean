import TOD2_ANY_END_KID_ACTUAL_NATIVE_LAPSE_SHIFT_UNIFORM_LIMIT_R4
open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The original lower-slot Killing rows can be paired before raising
anything: true orthogonality to a normalized null line passes to
the Euclidean pairing with the same limiting raised shift. -/
theorem other_end_actual_lower_KID_zero_pairing_passes_to_same_limit
    {X : Type*} (l : Filter X) [NeBot l]
    (T : X → Ix4 → ℝ) (k : X → Ix4 → ℝ) (Tlim : Ix4 → ℝ) (v : SpaceModel)
    (hT : ∀ i, Tendsto (fun x => T x i) l (𝓝 (Tlim i)))
    (hK : ∀ i, Tendsto (fun x => k x i) l (𝓝 (Fin.cases 1 (fun j : Ix3 => v j) i)))
    (hEq : ∀ᶠ x in l, ∑ i : Ix4, T x i*k x i = 0) :
    inner ℝ (WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)) v = -Tlim 0 := by
  have hSum : Tendsto (fun x => ∑ i : Ix4, T x i*k x i) l
      (𝓝 (∑ i : Ix4, Tlim i*Fin.cases 1 (fun j : Ix3 => v j) i)) :=
    tendsto_finsetSum _ (fun i _ => (hT i).mul (hK i))
  have hZero : Tendsto (fun x => ∑ i : Ix4, T x i*k x i) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hEq.mono (fun _ h => h.symm))
  have h := tendsto_nhds_unique hSum hZero
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cases_zero,mul_one,Fin.cases_succ] at h
  have hInner : inner ℝ (WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)) v = ∑ i : Ix3, Tlim i.succ*v i := by
    simp [PiLp.inner_apply,mul_comm]
  rw [hInner]
  linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_lower_KID_zero_pairing_passes_to_same_limit
