import C30RSeatSpin.OriginalPhysicalTheSameScaledCylindricalRimReadsEveryFinalGraphEventInItsOwnOriginalCorotatingSpacetimeDilationR2
import C30RSeatSpin.OriginalPhysicalTheSameFinalGraphAngularRecutKeepsItsPhysicalLogarithmicDepthWhileProducingTheTrueSmoothAlphaCollarR2
import C30RSeatSpin.OriginalPhysicalTheSameFixedAlphaFinalGraphFirstJetsConvergeToTheirOwnZeroTimePhysicalColumnsR3

/-! The final graph's exact pointwise fixed-alpha read is a consequence
of the literal depth-preserving recut and the old material zero clock.
There is no new assertion equating two independently chosen angular
or radial sections. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ×ℝ)
local notation "W" => SpaceModel
local notation "PC" => 𝓘(ℝ,E)
local notation "KM" => RModel.prod PC

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C]

local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1300000 in
theorem the_literal_alpha_recut_pays_the_exact_final_event_at_each_actual_positive_radius_without_a_sign_premise_on_the_entire_chart
    (N : RestActualOriginalPhysicalEndReceipt H τ) (time : M→ℝ)
    (clock : ∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (k l : OpenPartialHomeomorph Q (ℝ×C)) (b δ : ℝ)
    (bd : Real.exp (-b)≤δ) (kt : k.target=Ioi b×ˢ(univ:Set C)) (lk : l.source=k.source)
    (up : Bool) (P : ℝ→C→C) (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C)
    (invariant : ∀t y,Γ (Φ (y,t))=Γ y)
    (zero : ∀d>b,∀θ : C,
      let p := J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0)
    (σ : Q→H.actualOutsideOpen) (σq : ∀q,H.actualOrbitProjection (σ q)=q) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let G := fun (r t : ℝ) (y : C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    let u := fun q=>orientedStationaryTime up (time (σ q).val)
    let a := fun q=>P (u q) (k q).2
    ContMDiffOn CutModel KM ∞ k k.source → ContMDiffOn KM CutModel ∞ k.symm k.target →
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    (∀q∈k.source,l q=((k q).1,Φ (a q,Real.exp (-(k q).1)*u q))) →
    ∀(i : C)(s : ℝ)(e : OpenPartialHomeomorph Q W),e.source⊆l.source →
      (∀x∈e.target,l (e.symm x)=(s-Real.log (x 0),(chartAt E i).symm (originalCylinderAxisCL x).2) ∧
        (l (e.symm x)).1= -Real.log (Real.exp (-s)*x 0)) →
      ∀x∈e.target,0<x 0→
        let q := e.symm x
        let v := Real.exp (-s)*u q
        let η := a q
        Φ (η,(actualEndFixedAlphaRadius x)*v)=(chartAt E i).symm (actualEndFixedAlphaDirection x) ∧
        ∀j:C,η∈(chartAt E j).source →
          (σ q).val=originalChargedScaledCorotatingEvent J j Γ Φ (Real.exp (-s))
            (originalChargedNativePhaseVector (v,actualEndFixedAlphaRadius x,(chartAt E j) η)) := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro G u a kf ki eqv recut i s e es er x hx ep q v η
  have ql : q∈l.source := es (e.map_target hx)
  have qk : q∈k.source := lk ▸ ql
  have hd : (k q).1=s-Real.log (x 0) := by
    rw [←congrArg Prod.fst (recut q qk)]
    exact congrArg Prod.fst (er x hx).1
  have ers : Real.exp (-(k q).1)=Real.exp (-s)*x 0 := by
    rw [hd,show -(s-Real.log (x 0))= -s+Real.log (x 0) by ring,Real.exp_add,Real.exp_log ep]
  have rAxis : actualEndFixedAlphaRadius x=x 0 := rfl
  have aAxis : actualEndFixedAlphaDirection x=(originalCylinderAxisCL x).2 := rfl
  have phase : Φ (η,(actualEndFixedAlphaRadius x)*v)=(chartAt E i).symm (actualEndFixedAlphaDirection x) := by
    rw [rAxis,aAxis]
    change Φ (a q,x 0*(Real.exp (-s)*u q))=_
    rw [show x 0*(Real.exp (-s)*u q)=Real.exp (-(k q).1)*u q by rw [ers];ring]
    exact (congrArg Prod.snd (recut q qk)).symm.trans (congrArg Prod.snd (er x hx).1)
  refine ⟨phase,?_⟩
  intro j hj
  let θ := (k q).2
  let χ := chartAt E θ
  obtain ⟨e₀,eS,eT,ef,ei,forward,back,calendar⟩ :=
    the_same_original_normalized_degenerate_log_product_has_a_genuine_scaled_three_dimensional_chart_in_each_of_its_own_angular_rooms
      k χ b s kt kf ki (contMDiffOn_chart (I:=PC)) (contMDiffOn_chart_symm (I:=PC))
  have owns : q∈e₀.source := by rw [eS];exact ⟨qk,mem_chart_source E θ⟩
  let y := e₀ q
  have hy : y∈e₀.target := e₀.map_source owns
  have eqQ : e₀.symm y=q := e₀.left_inv owns
  have oldangle : χ.symm (originalCylinderAxisCL y).2=θ := by
    have V := congrArg Prod.snd (forward q owns)
    change (originalCylinderAxisCL y).2=χ θ at V
    rw [V,χ.left_inv (mem_chart_source E θ)]
  have yrad : y 0=x 0 := by
    have V := congrArg Prod.fst (forward q owns)
    change y 0=Real.exp (s-(k q).1) at V
    rw [hd,show s-(s-Real.log (x 0))=Real.log (x 0) by ring,Real.exp_log ep] at V
    exact V
  have source₀ : e₀.source⊆k.source := by
    intro z hz
    rw [eS] at hz
    exact hz.1
  have oldRead := the_actual_final_graph_uses_the_same_degenerate_end_time_and_moving_angle_in_its_original_rescaled_spacetime_event
    N time clock k b δ bd kt up P J Γ Φ invariant zero σ σq eqv θ s e₀
      source₀ eT back y hy
  have physical := oldRead.2 j (by
    change P (orientedStationaryTime up (time (σ (e₀.symm y)).val)) (χ.symm (originalCylinderAxisCL y).2) ∈ _
    rw [eqQ,oldangle]
    exact hj)
  change (σ (e₀.symm y)).val=originalChargedScaledCorotatingEvent J j Γ Φ (Real.exp (-s))
    (originalChargedNativePhaseVector ((Real.exp (-s))*orientedStationaryTime up (time (σ (e₀.symm y)).val),y 0,
      (chartAt E j) (P (orientedStationaryTime up (time (σ (e₀.symm y)).val)) (χ.symm (originalCylinderAxisCL y).2)))) at physical
  rw [eqQ,yrad,oldangle] at physical
  rw [rAxis]
  exact physical

#print axioms the_literal_alpha_recut_pays_the_exact_final_event_at_each_actual_positive_radius_without_a_sign_premise_on_the_entire_chart

end
end EMClassification.Tod3.C30RSeatFlux
