import C30RTod5TheSameSelectedWhollyOrPartlyAttainedFiniteEndPaysAllMeasuredOldCentersFromItsOwnGenuineNormalizedMixedRoomR2
import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
local notation "PC" => (RModel.prod I₂)
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C][TopologicalSpace D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- This is a genuine label restriction of the same physical chart,
with the identical spacetime writer, tensor, original open room, and
angular map in both directions. No actual or missing corner changes. -/
def c30rTod5RestrictTheActualMixedAngularReceiverToItsOwnNear
    {J:A×D→M}{κ:ℝ}{i:D}(B:OriginalCountedPhysicalRindlerPatch H J κ i):
    OriginalCountedPhysicalRindlerPatch H J κ i :=
  { B with
    θ:=B.θ.restrOpen B.near B.open_near
    use:=fun y hy=>by rw [OpenPartialHomeomorph.restrOpen_source];exact ⟨B.use hy,hy⟩ }

/-- The inverse angular chart is smooth because its own fixed positive
mark is a genuine original stationary zero event. Take the original
product inverse and its genuine logarithmic orbit chart at that very
event. No smoothness is assumed of a marking into a virtual carrier. -/
theorem c30rTod5_the_actual_mixed_near_angle_inverse_is_smooth_from_its_positive_material_diagonal_and_same_original_logarithmic_product
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (mark:C≃ₜD)(J:A×D→M)(κ l low:ℝ)(i:D)
    (B:OriginalCountedPhysicalRindlerPatch H J κ i):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let B' :=c30rTod5RestrictTheActualMixedAngularReceiverToItsOwnNear B
    let a:=mark.toOpenPartialHomeomorph.trans B'.θ
    e.target=Ioi low×ˢ(univ:Set C)→ContMDiffOn CutModel PC ∞ e e.source→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))→
    ContMDiffOn I₂ I₂ ∞ a.symm a.target:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro B' a target es zero
  let s:=max l (max low (-Real.log B.ζ))+1
  have ls:l<s:=by dsimp only [s];linarith [le_max_left l (max low (-Real.log B.ζ))]
  have ls':low<s:=by
    dsimp only [s]
    linarith [(le_max_left low (-Real.log B.ζ)).trans (le_max_right l (max low (-Real.log B.ζ)))]
  have zs:-Real.log B.ζ<s:=by
    dsimp only [s]
    linarith [(le_max_right low (-Real.log B.ζ)).trans (le_max_right l (max low (-Real.log B.ζ)))]
  let r:=Real.exp (-s)
  have rp:0<r:=Real.exp_pos _
  have rz:r≤B.ζ:=by
    have f:=Real.exp_lt_exp.mpr (neg_lt_neg zs)
    rw [neg_neg,Real.exp_log B.positive] at f
    exact f.le
  let F:=fun y:A=>c30rTod5LiftArmScreen y+r • (eAxis 0+eAxis 1)
  have fd:ContDiff ℝ ∞ F:=((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).add contDiff_const
  have Ax(y:A)(hy:y∈a.target):B.X (F y)=(N.product (0,e.symm (s,a.symm y))).val ∧
      ContMDiffAt NativeSpaceTimeModel STModel ∞ B.X (F y):=by
    have src:=a.map_target hy
    have q:mark (a.symm y)∈B'.θ.source:=src.2
    have near:mark (a.symm y)∈B.near:=by
      change mark (a.symm y)∈(B.θ.restrOpen B.near B.open_near).source at q
      rw [OpenPartialHomeomorph.restrOpen_source] at q
      exact q.2
    have xy:B.θ (mark (a.symm y))=y:=a.right_inv hy
    have fo:F y∈B.O:=by
      rw [←xy]
      exact B.inside _ (B.foot _ near) r ⟨rp.le,rz⟩
    have t₀:F y 0=r:=by simp [F,c30rTod5LiftArmScreen,eAxis]
    have t₁:F y 1=r:=by simp [F,c30rTod5LiftArmScreen,eAxis]
    have foot:((F y) 2,(F y) 3)=y:=by ext <;> simp [F,c30rTod5LiftArmScreen,eAxis]
    obtain ⟨reg,_,phys,_,_⟩:=B.positive_room (F y) fo (t₀.symm ▸ rp) (t₁.symm ▸ rp)
    rw [t₀,t₁,foot,←xy,B.θ.left_inv (B.use near),xy] at phys
    exact ⟨phys.trans (zero s ls (a.symm y)).symm,reg.1⟩
  let X:=B.X∘F
  intro y hy
  let Y:A→H.actualOutsideOpen:=fun w=>if p:X w∈H.outside then ⟨X w,p⟩ else N.product (0,e.symm (s,a.symm y))
  let Y₀:=fun w:A=>(Y w).val
  have YX:EqOn Y₀ X a.target:=by
    intro w hw
    have o:X w∈H.outside:=by rw [show X w=_ from (Ax w hw).1];exact (N.product (0,e.symm (s,a.symm w))).property
    simp only [Y₀,Y,dif_pos o]
  have read(w:A)(hw:w∈a.target):Y w=N.product (0,e.symm (s,a.symm w)):=
    Subtype.ext ((YX hw).trans (Ax w hw).1)
  have fi:ContMDiffAt I₂ NativeSpaceTimeModel ∞ F y:=contMDiffAt_iff_contDiffAt.mpr fd.contDiffAt
  have YS:ContMDiffAt I₂ STModel ∞ Y y:=
    (ContMDiffAt.subtypeVal_comp_iff (I:=I₂) (I':=STModel) H.actualOutsideOpen Y y).mp
      (((Ax y hy).2.comp y fi).congr_of_eventuallyEq ((a.open_target.eventually_mem hy).mono (fun w hw=>YX hw)))
  let π:=Prod.snd∘N.product.symm∘Y
  have qs:ContMDiffAt I₂ CutModel ∞ π y:=
    contMDiff_snd.contMDiffAt.comp y (N.productInverseSmooth.contMDiffAt.comp y YS)
  have same(w:A)(hw:w∈a.target):π w=e.symm (s,a.symm w):=by
    change (N.product.symm (Y w)).2=_
    rw [read w hw,N.product.symm_apply_apply]
  have et(w:A):(s,a.symm w)∈e.target:=target.symm ▸ ⟨ls',mem_univ _⟩
  have eπ:π y∈e.source:=by rw [same y hy];exact e.map_target (et y)
  have native:ContMDiffAt I₂ I₂ ∞ (Prod.snd∘e∘π) y:=
    contMDiff_snd.contMDiffAt.comp y ((es.contMDiffAt (e.open_source.mem_nhds eπ)).comp y qs)
  have eq:a.symm=ᶠ[𝓝 y](Prod.snd∘e∘π):=(a.open_target.eventually_mem hy).mono (fun w hw=>by
    change a.symm w=(e (π w)).2
    rw [same w hw,e.right_inv (et w)])
  exact (native.congr_of_eventuallyEq eq).contMDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_near_angle_inverse_is_smooth_from_its_positive_material_diagonal_and_same_original_logarithmic_product
