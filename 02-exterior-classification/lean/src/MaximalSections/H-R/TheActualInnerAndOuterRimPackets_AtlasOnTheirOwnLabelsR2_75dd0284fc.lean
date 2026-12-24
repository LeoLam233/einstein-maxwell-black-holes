import integration_tod3.SpinActualSphericalCollarPolarReferenceIsSmoothInBothNativeDirections
import C30RTod5AnExactAngularHomeomorphismWritesTheSameGenuineSmoothAtlasOnTheLiftOfItsOwnOriginalAnglesR3
import C30RTod5EveryOriginalPhysicalAngleWritesItsLiteralOwnSmoothChartInTheCommonFillingModelR2

namespace EMClassification.Tod4
open Set Function Topology
open Tod3.SpinObstruction Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v
def C30RTod5SharpRimAngle {I:Type v}(Y:I→Type u):Option I→Type u
  | none=>ULift.{u} ActualEndUnitSphere
  | some i=>Y i

instance {I:Type v}{Y:I→Type u}[∀i,TopologicalSpace (Y i)](j:Option I):
    TopologicalSpace (C30RTod5SharpRimAngle Y j):=by
  cases j with
  | none=>exact inferInstanceAs (TopologicalSpace (ULift.{u} ActualEndUnitSphere))
  | some i=>exact inferInstanceAs (TopologicalSpace (Y i))

instance {I:Type v}{Y:I→Type u}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)](j:Option I):
    CompactSpace (C30RTod5SharpRimAngle Y j):=by
  cases j with
  | none=>
    letI:CompactSpace ActualEndUnitSphere:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
    exact (Homeomorph.ulift.symm : ActualEndUnitSphere≃ₜULift.{u} ActualEndUnitSphere).compactSpace
  | some i=>exact inferInstanceAs (CompactSpace (Y i))

def C30RTod5SharpRimVectorModel {I:Type v}:Option I→Type
  | none=>EuclideanSpace ℝ (Fin 2)
  | some _=>ℝ×ℝ

instance {I:Type v}(j:Option I):NormedAddCommGroup (C30RTod5SharpRimVectorModel j):=by
  cases j with
  | none=>exact inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
  | some i=>exact inferInstanceAs (NormedAddCommGroup (ℝ×ℝ))

instance {I:Type v}(j:Option I):NormedSpace ℝ (C30RTod5SharpRimVectorModel j):=by
  cases j with
  | none=>exact inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)))
  | some i=>exact inferInstanceAs (NormedSpace ℝ (ℝ×ℝ))

/-- Passage to the single product angle type required by a genuine
finite cut keeps the inner material labels literally unchanged. The
outer label is lifted only to match universes, and its round ambient
sphere structure is still the very same smooth manifold. -/
structure C30RTod5ActualSharpFillingRimAtlas
    {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
    {I:Type v}(Y:I→Type u)[∀i,TopologicalSpace (Y i)] where
  ch : ∀j:Option I,ChartedSpace (C30RTod5SharpRimVectorModel j) (C30RTod5SharpRimAngle Y j)
  log : ∀j:Option I,OpenPartialHomeomorph Q (ℝ×C30RTod5SharpRimAngle Y j)
  base : Option I→ℝ
  target : ∀j,(log j).target=Ioi (base j)×ˢ(univ:Set (C30RTod5SharpRimAngle Y j))
  logSmooth : letI:=ch; ∀j,ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,C30RTod5SharpRimVectorModel j)) ∞ (log j) (log j).source
  invSmooth : letI:=ch; ∀j,ContMDiffOn (RModel.prod 𝓘(ℝ,C30RTod5SharpRimVectorModel j)) CutModel ∞ (log j).symm (log j).target
  angle : ∀j:Option I,C30RTod5SharpRimAngle Y j→OpenPartialHomeomorph (C30RTod5SharpRimAngle Y j) (ℝ×ℝ)
  angleCover : ∀j y,y∈(angle j y).source
  angleSmooth : letI:=ch; ∀j y,ContMDiffOn 𝓘(ℝ,C30RTod5SharpRimVectorModel j) 𝓘(ℝ,ℝ×ℝ) ∞ (angle j y) (angle j y).source
  angleInvSmooth : letI:=ch; ∀j y,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,C30RTod5SharpRimVectorModel j) ∞ (angle j y).symm (angle j y).target

theorem c30rTod5_the_actual_end_packets_supply_one_finite_cut_atlas_with_their_unchanged_log_depths_and_native_angles
    {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
    {I:Type v}(Y:I→Type u)[∀i,TopologicalSpace (Y i)]
    [∀i,ChartedSpace (ℝ×ℝ) (Y i)][∀i,IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (Y i)]
    [Fact (Module.finrank ℝ SpaceModel=2+1)]
    (out:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (ot:out.target=Ioi r×ˢ(univ:Set ActualEndUnitSphere))
    (os:ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ out out.source)
    (oi:ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ out.symm out.target)
    (inr:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(l:I→ℝ)
    (it:∀i,(inr i).target=Ioi (l i)×ˢ(univ:Set (Y i)))
    (is:∀i,ContMDiffOn CutModel (RModel.prod 𝓘(ℝ,ℝ×ℝ)) ∞ (inr i) (inr i).source)
    (ii:∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,ℝ×ℝ)) CutModel ∞ (inr i).symm (inr i).target):
    ∃ A:C30RTod5ActualSharpFillingRimAtlas (Q:=Q) Y,
      A.base none=r ∧ (∀i,A.base (some i)=l i) ∧
      (A.log none).source=out.source ∧ (∀q,A.log none q=((out q).1,ULift.up (out q).2)) ∧
      ∀i,A.log (some i)=inr i:=by
  let F:ULift.{u} ActualEndUnitSphere≃ₜActualEndUnitSphere:=Homeomorph.ulift
  obtain ⟨cho,eo,mano,src,tar,rd,fs,rs⟩:=
    c30rTod5_a_literal_angular_homeomorphism_lifts_the_same_smooth_log_product_in_both_directions
      (E:=EuclideanSpace ℝ (Fin 2)) F out r ot os oi
  let ch:∀j:Option I,ChartedSpace (C30RTod5SharpRimVectorModel j) (C30RTod5SharpRimAngle Y j)
    | none=>cho
    | some i=>inferInstanceAs (ChartedSpace (ℝ×ℝ) (Y i))
  letI:∀j:Option I,ChartedSpace (C30RTod5SharpRimVectorModel j) (C30RTod5SharpRimAngle Y j):=ch
  letI manif (j:Option I):IsManifold 𝓘(ℝ,C30RTod5SharpRimVectorModel j) ∞ (C30RTod5SharpRimAngle Y j):=by
    cases j with
    | none=>exact mano
    | some i=>exact inferInstanceAs (IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (Y i))
  let e:∀j:Option I,OpenPartialHomeomorph Q (ℝ×C30RTod5SharpRimAngle Y j)
    | none=>eo
    | some i=>inr i
  let a:Option I→ℝ
    | none=>r
    | some i=>l i
  let L:(j:Option I)→C30RTod5SharpRimVectorModel j≃L[ℝ](ℝ×ℝ):=by
    intro j
    cases j with
    | none=>
      change EuclideanSpace ℝ (Fin 2)≃L[ℝ](ℝ×ℝ)
      exact ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    | some i=>exact ContinuousLinearEquiv.refl ℝ (ℝ×ℝ)
  let θ(j:Option I)(y:C30RTod5SharpRimAngle Y j):=
    c30rTod5WriteTheOriginalAngularChartInTheCommonFillingModel (L j) y
  have Ang(j:Option I)(y:C30RTod5SharpRimAngle Y j):
      y∈(θ j y).source ∧
      ContMDiffOn 𝓘(ℝ,C30RTod5SharpRimVectorModel j) 𝓘(ℝ,ℝ×ℝ) ∞ (θ j y) (θ j y).source ∧
      ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,C30RTod5SharpRimVectorModel j) ∞ (θ j y).symm (θ j y).target:=
    (c30rTod5_the_real_angular_room_in_the_common_filling_model_keeps_its_original_domain_and_both_of_its_smooth_directions (L j) y).2
  let A:C30RTod5ActualSharpFillingRimAtlas (Q:=Q) Y:=
    {ch:=ch, log:=e, base:=a, angle:=θ, angleCover:=fun j y=>(Ang j y).1
     angleSmooth:=fun j y=>(Ang j y).2.1, angleInvSmooth:=fun j y=>(Ang j y).2.2
     target:=by
       intro j
       cases j with
       | none=>exact tar
       | some i=>exact it i
     logSmooth:=by
       intro j
       cases j with
       | none=>exact fs
       | some i=>exact is i
     invSmooth:=by
       intro j
       cases j with
       | none=>exact rs
       | some i=>exact ii i }
  exact ⟨A,rfl,(fun i=>rfl),src,rd,(fun i=>rfl)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5ActualSharpFillingRimAtlas
#print axioms EMClassification.Tod4.c30rTod5_the_actual_end_packets_supply_one_finite_cut_atlas_with_their_unchanged_log_depths_and_native_angles
