import C30RTod5TheActualInnerAndOuterRimPacketsDetermineOneCanonicalHeterogeneousAngularAtlasOnTheirOwnLabelsR2
namespace EMClassification.Tod4
open Set Function Topology
open Tod3.SpinObstruction Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v

theorem c30rTod5_the_same_actual_inner_and_outer_packets_retains_their_given_angle_models_and_literal_terminal_readers
    {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
    {I:Type v}(Y:I→Type u)[∀i,TopologicalSpace (Y i)]
    [cy:∀i,ChartedSpace (ℝ×ℝ) (Y i)][∀i,IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (Y i)]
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
      (∀i,A.log (some i)=inr i) ∧
      (∀i,A.ch (some i)=cy i) ∧
      ∃ L:(j:Option I)→C30RTod5SharpRimVectorModel j≃L[ℝ](ℝ×ℝ),
        letI:=A.ch
        letI:ChartedSpace (C30RTod5SharpRimVectorModel (none:Option I)) (ULift.{u} ActualEndUnitSphere):=A.ch none
        (∀j,IsManifold 𝓘(ℝ,C30RTod5SharpRimVectorModel j) ∞ (C30RTod5SharpRimAngle Y j)) ∧
        (∀j y,∀u,A.angle j y u=L j (extChartAt 𝓘(ℝ,C30RTod5SharpRimVectorModel j) y u)) ∧
        (∀j y,∀z,(A.angle j y).symm z=(extChartAt 𝓘(ℝ,C30RTod5SharpRimVectorModel j) y).symm ((L j).symm z)) ∧
        ContMDiff 𝓘(ℝ,C30RTod5SharpRimVectorModel (none:Option I)) (𝓡 2) ∞
          (fun y : C30RTod5SharpRimAngle Y none=>y.down) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ,C30RTod5SharpRimVectorModel (none:Option I)) ∞
          (fun y:ActualEndUnitSphere=>(ULift.up y:C30RTod5SharpRimAngle Y (none:Option I))) :=by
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
  letI:ChartedSpace (C30RTod5SharpRimVectorModel (none:Option I)) (ULift.{u} ActualEndUnitSphere):=ch none
  have outerS:ContMDiff 𝓘(ℝ,C30RTod5SharpRimVectorModel (none:Option I)) (𝓡 2) ∞
      (fun y : C30RTod5SharpRimAngle Y none=>y.down):=by
    let k : ULift.{u} ActualEndUnitSphere→Q:=fun y=>eo.symm (r+1,y)
    have m₁:MapsTo (fun y:ULift.{u} ActualEndUnitSphere=>(r+1,y)) univ eo.target:=by
      intro y _
      rw [tar]
      exact ⟨show r<r+1 from lt_add_one r,mem_univ _⟩
    have ks:ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) CutModel ∞ k:=by
      rw [←contMDiffOn_univ]
      exact rs.comp (contMDiff_const.contMDiffOn.prodMk contMDiff_id.contMDiffOn) m₁
    have kSource:MapsTo k univ out.source:=fun y _=>src ▸ eo.map_target (m₁ (mem_univ y))
    have sm:ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) (RModel.prod (𝓡 2)) ∞ (out∘k) univ:=
      os.comp ks.contMDiffOn kSource
    have eq:∀y:ULift.{u} ActualEndUnitSphere,(out (k y)).2=y.down:=by
      intro y
      have z:=congrArg Prod.snd (eo.right_inv (m₁ (mem_univ y)))
      change (eo (k y)).2=y at z
      rw [show (eo (k y)).2=ULift.up ((out (k y)).2) from congrArg Prod.snd (rd (k y))] at z
      exact congrArg ULift.down z
    apply contMDiffOn_univ.mp
    exact ((contMDiff_snd.comp_contMDiffOn sm).congr (fun y _=>(eq y).symm))
  have outerUp:ContMDiff (𝓡 2) 𝓘(ℝ,C30RTod5SharpRimVectorModel (none:Option I)) ∞
      (fun y:ActualEndUnitSphere=>(ULift.up y:C30RTod5SharpRimAngle Y (none:Option I))):=by
    let k : ActualEndUnitSphere→Q:=fun y=>out.symm (r+1,y)
    have m₁:MapsTo (fun y:ActualEndUnitSphere=>(r+1,y)) univ out.target:=by
      intro y _
      rw [ot]
      exact ⟨show r<r+1 from lt_add_one r,mem_univ _⟩
    have ks:ContMDiff (𝓡 2) CutModel ∞ k:=by
      rw [←contMDiffOn_univ]
      exact oi.comp (contMDiff_const.contMDiffOn.prodMk contMDiff_id.contMDiffOn) m₁
    have kSource:MapsTo k univ eo.source:=fun y _=>src.symm ▸ out.map_target (m₁ (mem_univ y))
    have sm:ContMDiffOn (𝓡 2) (RModel.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) ∞ (eo∘k) univ:=
      fs.comp ks.contMDiffOn kSource
    have eq:∀y:ActualEndUnitSphere,(eo (k y)).2=ULift.up y:=by
      intro y
      have z:=congrArg Prod.snd (rd (k y))
      change (eo (k y)).2=ULift.up ((out (k y)).2) at z
      change (eo (k y)).2=ULift.up y
      rw [z,show out (k y)=(r+1,y) from out.right_inv (m₁ (mem_univ y))]
    apply contMDiffOn_univ.mp
    exact ((contMDiff_snd.comp_contMDiffOn sm).congr (fun y _=>(eq y).symm))
  refine ⟨A,rfl,(fun i=>rfl),src,rd,(fun i=>rfl),(fun i=>rfl),L,manif,?_,?_,outerS,outerUp⟩
  · intro j y u
    rfl
  · intro j y z
    rfl
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_inner_and_outer_packets_retains_their_given_angle_models_and_literal_terminal_readers
