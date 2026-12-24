import C30RTod5TheActualFourDimensionalBarrierMeanIsASmoothFunctionOfItsOwnPressureAdmissibleFirstJetR2
import C30RTod5TheTrueCompactModelJetChamberRetainsItsStrictInnerBarrierSignsUnderTheOriginalLinearScaledErrorR2
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- Both actual barrier signs on any selected fixed-ratio band.
The candidate domain includes a radial cutoff since its true first jet,
rather than an independently chosen residual, is the quantity compared.
Positive physical pressure and negative determinant of the perturbed
graphs are outputs of the one compact model chamber. -/
theorem c30rTod5_the_same_actual_scaled_degenerate_barrier_metric_keeps_positive_pressure_and_both_true_four_dimensional_curvature_signs
    {I : Type*} (K : Set C30RTod5BarrierFirstJet) (KC : IsCompact K)
    (KO : K⊆c30rTod5BarrierFirstJetDomain)
    (G M : Bool→ℝ→Cov2) (q : Bool→ℝ→GraphSlopeField)
    (x : Bool→ℝ→I→SpaceTimeModel) (U : Bool→ℝ→Set SpaceTimeModel)
    (p c D : ℝ) (p₀ : 0<p) (p₁ : p<1) (c₀ : 0<c) (D₀ : 0≤D)
    (room : ∀ b e,e∈Ioc (0:ℝ) 1 → IsOpen (U b e))
    (loc : ∀ b e i,e∈Ioc (0:ℝ) 1 → x b e i∈U b e)
    (sG : ∀ b e,e∈Ioc (0:ℝ) 1 →
      ∀ i j,ContDiffOn ℝ ∞ (fun z=>G b e z i j) (U b e))
    (sq : ∀ b e,e∈Ioc (0:ℝ) 1 →
      ∀ j,ContDiffOn ℝ ∞ (fun z=>q b e z j) (U b e))
    (sym : ∀ b e i,e∈Ioc (0:ℝ) 1 → (G b e (x b e i)).transpose=G b e (x b e i)) :
    let S := fun (G : Cov2) (q : GraphSlopeField) (z : SpaceTimeModel)=>
      let f : SpaceTimeModel→C30RTod5BarrierSlot := fun y=>(G y,q y)
      ((f z,fun i=>fderiv ℝ f z (eAxis i)):C30RTod5BarrierFirstJet)
    (∀ b e i,e∈Ioc (0:ℝ) 1 →
      S (M b e) (q b e) (x b e i)∈K ∧
        ‖S (G b e) (q b e) (x b e i)-S (M b e) (q b e) (x b e i)‖≤D*e) →
    (∀ e i,e∈Ioc (0:ℝ) 1 →
      c30rTod5NativeBarrierMeanFromFirstJet (S (M false e) (q false e) (x false e i))≤ -c*e^(1-p)) →
    (∀ e i,e∈Ioc (0:ℝ) 1 →
      c*e^(1-p)≤c30rTod5NativeBarrierMeanFromFirstJet (S (M true e) (q true e) (x true e i))) →
    ∃ η>0,∀ e∈Ioo (0:ℝ) η,∀ i,
      (∀ b,(G b e (x b e i)).det<0 ∧ 0<stationaryGraphPressure (G b e) (q b e) (x b e i)) ∧
      chartVectorDivergence (G false e) (stationaryGraphNormalCoord (G false e) (q false e)) (x false e i)≤
        -(c/2)*e^(1-p) ∧
      (c/2)*e^(1-p)≤
        chartVectorDivergence (G true e) (stationaryGraphNormalCoord (G true e) (q true e)) (x true e i) := by
  intro S spot minus plus
  let _ : FiniteDimensional ℝ C30RTod5BarrierFirstJet := by
    change FiniteDimensional ℝ (C30RTod5BarrierSlot×(Ix4→C30RTod5BarrierSlot))
    infer_instance
  let _ : ProperSpace C30RTod5BarrierFirstJet := FiniteDimensional.proper ℝ _
  let O := c30rTod5BarrierFirstJetDomain
  let f := c30rTod5NativeBarrierMeanFromFirstJet
  let old := fun b e i=>S (M b e) (q b e) (x b e i)
  let new := fun b e i=>S (G b e) (q b e) (x b e i)
  obtain ⟨baseO,OO,_,fD⟩ := c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain
  have spot' (b : Bool) (e : ℝ) (i : I) (E : e∈Ioc (0:ℝ) 1) :
      old b e i∈K ∧ dist (new b e i) (old b e i)≤D*e := by
    rw [dist_eq_norm]
    exact spot b e i E
  obtain ⟨η,η₀,H⟩ :=
    c30rTod5_the_same_actual_scaled_first_jet_error_is_smaller_than_both_degenerate_inner_barrier_curvature_margins
      O K OO KC KO f (fD.of_le (by simp)) p c D p₀ p₁ c₀ D₀ old new spot' minus plus
  refine ⟨min η 1,lt_min η₀ zero_lt_one,?_⟩
  intro e E i
  have Ee : e∈Ioo (0:ℝ) η := ⟨E.1,(lt_min_iff.mp E.2).1⟩
  have E1 : e∈Ioc (0:ℝ) 1 := ⟨E.1,(lt_min_iff.mp E.2).2.le⟩
  obtain ⟨m0,m1,h0,h1⟩ := H e Ee i
  have V (b : Bool) : new b e i∈O := by cases b; exact m0; exact m1
  have read (b : Bool) : c30rTod5NativeBarrierMeanFromFirstJet (new b e i)=
      chartVectorDivergence (G b e) (stationaryGraphNormalCoord (G b e) (q b e)) (x b e i) := by
    let d : SpaceTimeModel→C30RTod5BarrierSlot := fun z=>(G b e z,q b e z)
    let W := U b e∩d ⁻¹' c30rTod5BarrierSlotDomain
    have cd : ContinuousOn d (U b e) :=
      (continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(sG b e E1 i j).continuousOn))).prodMk
        (continuousOn_pi.mpr (fun j=>(sq b e E1 j).continuousOn))
    have WO : IsOpen W := cd.isOpen_inter_preimage (room b e E1) baseO
    have ins : x b e i∈W := ⟨loc b e i E1,(V b).1⟩
    exact c30rTod5_the_actual_coordinate_mean_curvature_is_exactly_its_own_admissible_native_first_jet_scalar
      (G b e) (q b e) W WO (fun i j=>(sG b e E1 i j).mono (fun _ Q=>Q.1))
      (fun j=>(sq b e E1 j).mono (fun _ Q=>Q.1)) (fun _ Q=>Q.2) (x b e i) ins (sym b e i E1)
  change c30rTod5NativeBarrierMeanFromFirstJet (new false e i)≤_ at h0
  change _≤c30rTod5NativeBarrierMeanFromFirstJet (new true e i) at h1
  rw [read false] at h0
  rw [read true] at h1
  exact ⟨fun b=>(V b).1,h0,h1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_scaled_degenerate_barrier_metric_keeps_positive_pressure_and_both_true_four_dimensional_curvature_signs