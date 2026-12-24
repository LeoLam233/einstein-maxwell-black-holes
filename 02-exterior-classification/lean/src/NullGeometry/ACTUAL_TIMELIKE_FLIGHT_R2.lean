import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem future_timelike_on_flight {c : ℝ → M × SpaceTimeModel} {s : ℝ}
    (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r) (hs : 0 ≤ s)
    (he : H.flightEnergy (c s) < 0) (hv : H.flightDirection (c s) < 0) :
    ∀ r ∈ Icc (0:ℝ) s, FutureTimelike H.g H.timeDirection (c r).1 (c r).2 := by
  have hE (r : ℝ) (hr : r ∈ Icc (0:ℝ) s) : H.flightEnergy (c r) < 0 :=
    (energy_constant_on_flight hc hr).trans_lt he
  have hV (r : ℝ) (hr : r ∈ Icc (0:ℝ) s) : H.flightDirection (c r) ≠ 0 := by
    intro hh
    have hNZ : (c r).2 ≠ 0 := by
      intro h
      have ht := hE r hr
      let B : ChartBilinear := H.g (c r).1
      change B (c r).2 (c r).2 < 0 at ht
      rw [h,map_zero B,zero_apply] at ht
      exact (lt_irrefl (0:ℝ)) ht
    exact not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz (c r).1 (c r).2
      (H.timeDirection (c r).1) hNZ (hE r hr).le hh) (H.timelike_direction (c r).1)
  have hcont : ContinuousOn (fun r => H.flightDirection (c r)) (Icc 0 s) :=
    fun r hr => (hc r hr).direction_continuous.continuousWithinAt
  have hF := actual_interval_sign hcont hV (right_mem_Icc.mpr hs) hv
  exact fun r hr => ⟨hE r hr,hF r hr⟩

theorem Flight.chronological_of_timelike_endpoint {s : ℝ} {u v : M × SpaceTimeModel}
    (h : H.Flight s u v) (hs : 0 < s)
    (he : H.flightEnergy v < 0) (hv : H.flightDirection v < 0) :
    Chronological H.g H.timeDirection u.1 v.1 := by
  obtain ⟨_,c,h₀,h₁,hc⟩ := h
  have hf := future_timelike_on_flight hc hs.le (h₁.symm ▸ he) (h₁.symm ▸ hv)
  let d : ℝ → M := Prod.fst ∘ c
  let α := positiveAffineCut 0 s
  have hα : Continuous α := by unfold α positiveAffineCut; fun_prop
  have hI (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : α r ∈ Icc (0:ℝ) s := by
    change 0+(s-0)*r ∈ Icc 0 s
    simp only [zero_add,sub_zero]
    exact ⟨mul_nonneg hs.le hr.1,mul_le_of_le_one_right hs.le hr.2⟩
  have hd : ContinuousOn d (Icc 0 s) := fun r hr => (hc r hr).cont.continuousWithinAt
  apply Relation.TransGen.single
  refine ⟨d ∘ α,?_,?_,hd.comp hα.continuousOn hI,?_⟩
  · change d (0+(s-0)*0) = u.1
    rw [mul_zero,add_zero]
    exact congrArg Prod.fst h₀
  · change d (0+(s-0)*1) = v.1
    rw [sub_zero,mul_one,zero_add]
    exact congrArg Prod.fst h₁
  · intro r hr
    have hh := hI r (Ioo_subset_Icc_self hr)
    obtain ⟨hd',hjet⟩ := (hc (α r) hh).physical_jet
    have hα' : MDifferentiableAt RModel RModel α r :=
      mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt 0 s r).differentiableAt
    refine ⟨hd'.comp r hα',?_⟩
    change FutureTimelike H.g H.timeDirection (d (α r)) (velocity (d ∘ α) r)
    rw [velocity_positiveAffineCut d 0 s r hd',hjet,sub_zero]
    rcases hf (α r) hh with ⟨hB,hV⟩
    let B : ChartBilinear := H.g (d (α r))
    let W : SpaceTimeModel := (c (α r)).2
    let V : SpaceTimeModel := H.timeDirection (d (α r))
    change B W W < 0 at hB
    change B W V < 0 at hV
    constructor
    · change B (s • W) (s • W) < 0
      rw [map_smul B,smul_apply,map_smul (B W),smul_eq_mul,smul_eq_mul]
      exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs hB)
    · change B (s • W) V < 0
      rw [map_smul B,smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg hs hV

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.future_timelike_on_flight
#print axioms EMClassification.ClassificationInput.Flight.chronological_of_timelike_endpoint
