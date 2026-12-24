import RAY_ACTUAL_FLIGHT_ENERGY_R2
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2
import RAY_ACTUAL_FLIGHT_IN
import GEODESIC_ACTUAL_NORMAL_BARRIER_R2
import CAUSAL_POSITIVE_AFFINE_PIECE_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}
    {c : ℝ → M × SpaceTimeModel} {s : ℝ} {D : Set M}

theorem future_null_on_flight (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r) (hs : 0 ≤ s)
    (he : H.flightEnergy (c s) = 0) (hv : H.flightDirection (c s) < 0) :
    ∀ r ∈ Icc (0:ℝ) s, FutureCausal H.g H.timeDirection (c r).1 (c r).2 := by
  have hne : (c s).2 ≠ 0 := by
    intro hz
    let B : ChartBilinear := H.g (c s).1
    let V : SpaceTimeModel := H.timeDirection (c s).1
    change B (c s).2 V < 0 at hv
    rw [hz,map_zero,zero_apply] at hv
    exact (lt_irrefl (0:ℝ)) hv
  have hE (r : ℝ) (hr : r ∈ Icc (0:ℝ) s) : H.flightEnergy (c r) = 0 :=
    (energy_constant_on_flight hc hr).trans he
  have hV (r : ℝ) (hr : r ∈ Icc (0:ℝ) s) : H.flightDirection (c r) ≠ 0 := by
    intro he'
    have hNZ := geodesic_velocity_nonzero_on_flight hc hne hr
    have hpos := actualLorentz_nullPerp_nonnegative H.g H.lorentz (c r).1 (c r).2
      (H.timeDirection (c r).1) hNZ (hE r hr) he'
    exact (not_lt_of_ge hpos) (H.timelike_direction (c r).1)
  have hcont : ContinuousOn (fun r => H.flightDirection (c r)) (Icc 0 s) :=
    fun r hr => (hc r hr).direction_continuous.continuousWithinAt
  have hF := actual_interval_sign hcont hV (right_mem_Icc.mpr hs) hv
  exact fun r hr => ⟨(hE r hr).le,hF r hr⟩

theorem geodesic_piece_of_subinterval (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r)
    (hD : MapsTo (Prod.fst ∘ c) (Icc (0:ℝ) s) D)
    (hF : ∀ r ∈ Icc (0:ℝ) s, FutureCausal H.g H.timeDirection (c r).1 (c r).2)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) s) (hb : b ∈ Icc (0:ℝ) s) (hab : a < b) :
    CausalPieceIn H.g H.timeDirection D ⟨(c a).1,hD ha⟩ ⟨(c b).1,hD hb⟩ := by
  let d : ℝ → M := Prod.fst ∘ c
  let α := positiveAffineCut a b
  have hα : Continuous α := by unfold α positiveAffineCut; fun_prop
  have hI (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : α r ∈ Icc (0:ℝ) s := by
    change a+(b-a)*r ∈ Icc 0 s
    exact ⟨by linarith only [ha.1,mul_nonneg (sub_nonneg.mpr hab.le) hr.1],
      by linarith only [hb.2,mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr hab.le)]⟩
  have hd : ContinuousOn d (Icc 0 s) := fun r hr => (hc r hr).cont.continuousWithinAt
  refine ⟨d ∘ α,?_,?_,fun r hr => hD (hI r hr),hd.comp hα.continuousOn hI,?_⟩
  · change d (a+(b-a)*0) = d a
    rw [mul_zero,add_zero]
  · change d (a+(b-a)*1) = d b
    exact congrArg d (by ring)
  · intro r hr
    have h := hI r (Ioo_subset_Icc_self hr)
    obtain ⟨hd',hjet⟩ := (hc (α r) h).physical_jet
    have hα' : MDifferentiableAt RModel RModel α r :=
      mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt a b r).differentiableAt
    refine ⟨hd'.comp r hα',?_⟩
    change FutureCausal H.g H.timeDirection (d (α r)) (velocity (d ∘ α) r)
    rw [velocity_positiveAffineCut d a b r hd',hjet]
    have hs : 0 < b-a := sub_pos.mpr hab
    rcases hF (α r) h with ⟨hB,hV⟩
    let B : ChartBilinear := H.g (d (α r))
    let W : SpaceTimeModel := (c (α r)).2
    let V : SpaceTimeModel := H.timeDirection (d (α r))
    change B W W ≤ 0 at hB
    change B W V < 0 at hV
    constructor
    · change B ((b-a) • W) ((b-a) • W) ≤ 0
      rw [map_smul B,smul_apply,map_smul (B W),smul_eq_mul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (mul_nonpos_of_nonneg_of_nonpos hs.le hB)
    · change B ((b-a) • W) V < 0
      rw [map_smul B,smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg hs hV

theorem FlightIn.causal_piece {u v : M × SpaceTimeModel}
    (h : H.FlightIn D s u v) (hs : 0 < s)
    (he : H.flightEnergy v = 0) (hv : H.flightDirection v < 0) :
    CausalPieceIn H.g H.timeDirection D ⟨u.1,h.end_mem.1⟩ ⟨v.1,h.end_mem.2⟩ := by
  obtain ⟨hs',c,h₀,h₁,hc,hD⟩ := h
  have hF := future_null_on_flight hc hs' (show H.flightEnergy (c s) = 0 by rwa [h₁])
    (show H.flightDirection (c s) < 0 by rwa [h₁])
  have hpiece := geodesic_piece_of_subinterval hc hD hF (left_mem_Icc.mpr hs')
    (right_mem_Icc.mpr hs') hs
  have he₀ := congrArg Prod.fst h₀
  have he₁ := congrArg Prod.fst h₁
  rw [show (⟨(c 0).1,_⟩ : D) = ⟨u.1,_⟩ from Subtype.ext he₀,
    show (⟨(c s).1,_⟩ : D) = ⟨v.1,_⟩ from Subtype.ext he₁] at hpiece
  exact hpiece

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.future_null_on_flight
#print axioms EMClassification.ClassificationInput.geodesic_piece_of_subinterval
#print axioms EMClassification.ClassificationInput.FlightIn.causal_piece
