import TOD4_TOD5_S1_ACTUAL_OLD_CUT_TRUE_VISIBLE_HEIGHT_SMOOTH_FUTURE_CONORMAL_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem actualS1_nonlinear_native_transition_smooth_at_original_contact {p q y : M}
    (hp : y∈(extChartAt STModel p).source) (hq : y∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    ContDiffAt ℝ ∞ (f∘e.symm) (e y) := by
  intro e f
  let W := e.target∩e.symm ⁻¹' f.source
  have Wo : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_extChartAt_source q)
  have E : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
  have F : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ f f.source := by
    simpa only [f,extChartAt_source] using
      (contMDiffOn_extChartAt (I:=STModel) (x:=q) (n:=∞))
  have smooth : ContDiffOn ℝ ∞ (f∘e.symm) W := contMDiffOn_iff_contDiffOn.mp
    (F.comp (E.mono inter_subset_left) (fun _ z=>z.2))
  have Y : e y∈W := by
    exact ⟨e.map_source hp,by change e.symm (e y)∈f.source; rwa [e.left_inv hp]⟩
  exact smooth.contDiffAt (Wo.mem_nhds Y)

set_option maxHeartbeats 3500000 in
/-- The original retained old cut supplies its own smooth
height and strict future conormal in a nonlinear native
temporal product, using the original product differential
at the actual contact rather than replacing the box by
its affine approximation. -/
theorem ClassificationInput.actualS1_same_nonlinear_native_old_cut_height_has_its_true_smooth_positive_physical_conormal
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (F : (ℝ×SpaceModel)→SpaceTimeModel)
    (f : SpaceModel→ℝ) (x : SpaceModel) (fC : ContinuousAt f x)
    (FS : ContDiffAt ℝ ∞ F (f x,x)) :
    let e := extChartAt STModel q
    let w := fun y=>F (f y,y)
    let JF := fderiv ℝ F (f x,x)
    w x∈e.target →
    (∀ᶠ y in 𝓝 x,e.symm (w y)∈range H.cut.inclusion) →
    ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (w x) (JF (1,0)) →
    ContDiffAt ℝ ∞ f x ∧
      ∀ v : ℝ×SpaceModel,
        ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (w x) (JF v)→
        0<v.1-fderiv ℝ f x v.2 := by
  intro e w JF X cut V
  let p := e.symm (w x)
  have ps : p∈e.source := e.map_target X
  have ep : e p=w x := e.right_inv X
  obtain ⟨s,h⟩ := cut.self_of_nhds
  obtain ⟨E,U,Uo,UI,UD,UT,UE,UJ⟩ := H.actualS1_old_original_cut_produces_cooriented_native_room s
  let I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion) :=
    ⟨H.cut.inclusion s,E,U,Uo,UI,UD,UT,UE,UJ⟩
  have pI : p∈I.U := by
    change e.symm (w x)∈U
    rw [←h]
    exact UI
  have pc : p∈range H.cut.inclusion := cut.self_of_nhds
  let j := extChartAt STModel I.a
  let l := (Prod.fst : ℝ×SpaceModel→ℝ)∘I.e.symm
  let J := j∘e.symm
  let d := l∘J
  have jp : J (e p)=j p := congrArg j (e.left_inv ps)
  have sp := I.dom pI
  obtain ⟨SL,PL,_,_⟩ := I.jet p pI pc
  have JC : ContDiffAt ℝ ∞ J (e p) := actualS1_nonlinear_native_transition_smooth_at_original_contact ps sp
  have CS : ContDiffAt ℝ ∞ d (w x) := ep ▸ (jp.symm ▸ SL).comp _ JC
  have JD : HasFDerivAt J (actualTransitionJacobian q I.a p) (e p) :=
    (JC.differentiableAt (by simp)).hasFDerivAt
  let P := fderiv ℝ l (j p)
  have lD : HasFDerivAt l P (J (e p)) := by
    rw [jp]
    exact (SL.differentiableAt (by simp)).hasFDerivAt
  have DP : HasFDerivAt d (P.comp (actualTransitionJacobian q I.a p)) (w x) := by
    rw [←ep]
    exact lD.comp (e p) JD
  let D := d∘F
  have DS : ContDiffAt ℝ ∞ D (f x,x) := CS.comp (f x,x) FS
  have DD : HasFDerivAt D ((P.comp (actualTransitionJacobian q I.a p)).comp JF) (f x,x) :=
    DP.comp (f x,x) (FS.differentiableAt (by simp)).hasFDerivAt
  have Dpos (v : ℝ×SpaceModel)
      (Fv : ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (w x) (JF v)) :
      0<fderiv ℝ D (f x,x) v := by
    rw [DD.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    have K : ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (e p) (JF v) := ep.symm ▸ Fv
    exact PL _ ((actualS1_native_jacobian_transports_true_future_cone H.g H.timeDirection ps sp _).mp K)
  have wc : ContinuousAt w x := by
    let ψ : SpaceModel→ℝ×SpaceModel := fun y=>(f y,y)
    have pC : ContinuousAt ψ x := fC.prodMk continuousAt_id
    have FC : ContinuousAt F (ψ x) := FS.continuousAt
    exact FC.tendsto.comp pC.tendsto
  have ec : ContinuousAt e.symm (w x) :=
    (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds X)
  have rC : ContinuousAt (e.symm∘w) x := ec.comp wc
  have Z : ∀ᶠ y in 𝓝 x,D (f y,y)=0 := by
    filter_upwards [cut,rC.tendsto.eventually (I.o.mem_nhds pI)] with y Y U
    exact (I.eq0 _ U).mp Y
  let I₀ := ContinuousLinearMap.id ℝ (ℝ×SpaceModel)
  have Dj : ContDiffAt ℝ ∞ D (0+I₀ (f x,x)) := by
    simpa only [I₀,ContinuousLinearMap.id_apply,zero_add] using DS
  have Zj : ∀ᶠ y in 𝓝 x,D (0+I₀ (f y,y))=0 := by
    simpa only [I₀,ContinuousLinearMap.id_apply,zero_add] using Z
  have vert : 0<fderiv ℝ D (0+I₀ (f x,x)) (I₀ (1,0)) := by
    simpa only [I₀,ContinuousLinearMap.id_apply,zero_add] using Dpos (1,0) V
  have S := actualS1_same_continuous_height_is_smooth_from_its_true_defining_scalar I₀ 0 f x D fC Dj vert Zj
  refine ⟨S,fun v Fv=>?_⟩
  have R := actualS1_same_physical_defining_scalar_reads_exact_height_conormal
    I₀ 0 f x D (S.differentiableAt (by simp)) (Dj.differentiableAt (by simp)) Zj v
  simp only [I₀,ContinuousLinearMap.id_apply,zero_add] at R
  exact pos_of_mul_pos_right ((Dpos v Fv).trans_eq R) (Dpos (1,0) V).le

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_nonlinear_native_old_cut_height_has_its_true_smooth_positive_physical_conormal
