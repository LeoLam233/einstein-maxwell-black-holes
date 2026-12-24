import TOD4_S1_ACTUAL_DISTINGUISHED_CUT_COMPONENT_NATIVE_GERM
import TOD4_S1_ACTUAL_ORIGINAL_OLD_CUT_NATIVE_ROOM_COORIENTED_R3
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_NATIVE_PRODUCT_HAS_A_WHOLE_SMOOTH_INVERSE_ROOM_NOT_MERELY_ITS_CENTER_JET_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A smooth graph in an open physical chart, with the whole local
inverse, the unchanged parameter, and the germ of the indicated
subset of the original DOC. This chart is not a chart of the orbit
projection: that projection is allowed to have critical points. -/
def ActualS1InteriorWrittenSectionGerm
    (H : ClassificationInput (M:=M) (S:=S)) (G : Set H.outside) (p : H.outside) : Prop :=
  ∃ (m : M) (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (U V : Set (ℝ×SpaceModel)) (D : Set SpaceModel) (h : SpaceModel→ℝ),
    let e := extChartAt STModel m
    let q := F.symm (e p.val)
    p.val∈e.source∧e p.val∈F.target∧
    IsOpen U∧q∈U∧U⊆F.source∧ContDiffOn ℝ ∞ F U∧
    IsOpen V∧q∈V∧V⊆F.source∧ContDiffOn ℝ ∞ F.symm (F '' V)∧
    IsOpen D∧q.2∈D∧ContDiffOn ℝ ∞ h D∧q.1=h q.2∧
    ∀ᶠ z in 𝓝 p,z∈G↔(F.symm (e z.val)).1=h (F.symm (e z.val)).2

theorem ActualS1InteriorWrittenSectionGerm.congr
    {H : ClassificationInput (M:=M) (S:=S)} {G G' : Set H.outside} {p : H.outside}
    (A : ActualS1InteriorWrittenSectionGerm H G p) (B : ∀ᶠ z in 𝓝 p,z∈G'↔z∈G) :
    ActualS1InteriorWrittenSectionGerm H G' p := by
  obtain ⟨m,F,U,V,D,h,dom,tgt,Uo,qU,UF,Sm,Vo,qV,VF,inv,Do,qD,Sd,zero,germ⟩ := A
  exact ⟨m,F,U,V,D,h,dom,tgt,Uo,qU,UF,Sm,Vo,qV,VF,inv,Do,qD,Sd,zero,
    B.mp (germ.mono (fun _ P Q=>Q.trans P))⟩

set_option maxHeartbeats 6500000 in
/-- A small original parameter ball writes a preconnected
piece of the actual graph. Consequently the selected component
does not lose any of the smooth local zero sheet. -/
theorem ActualS1InteriorWrittenSectionGerm.connectedComponent_with_same_local_set
    {H : ClassificationInput (M:=M) (S:=S)} {G : Set H.outside} {o p : H.outside}
    (A : ActualS1InteriorWrittenSectionGerm H G p) (P : p∈connectedComponentIn G o) :
    ActualS1InteriorWrittenSectionGerm H (connectedComponentIn G o) p ∧
      (∀ᶠ u in 𝓝 p,u∈connectedComponentIn G o↔u∈G) := by
  have sub : connectedComponentIn G o⊆G := connectedComponentIn_subset G o
  obtain ⟨m,F,U,V,D,h,dom,tgt,Uo,qU,UF,Sm,Vo,qV,VF,inv,Do,qD,Sd,zero,germ⟩ := A
  let e := extChartAt STModel m
  let q := F.symm (e p.val)
  let w (x : SpaceModel) : ℝ×SpaceModel := (h x,x)
  let v : SpaceModel→SpaceTimeModel := F∘w
  let j : SpaceModel→M := e.symm∘v
  have wq : w q.2=q := Prod.ext zero.symm rfl
  have vq : v q.2=e p.val := by
    change F (w q.2)=e p.val
    rw [wq,F.right_inv tgt]
  have jq : j q.2=p.val := by
    change e.symm (v q.2)=p.val
    rw [vq,e.left_inv dom]
  have wc : ContinuousOn w D := Sd.continuousOn.prodMk continuousOn_id
  let B := D∩w⁻¹' U
  have Bo : IsOpen B := wc.isOpen_inter_preimage Do Uo
  have qB : q.2∈B := by
    refine ⟨qD,?_⟩
    change w q.2∈U
    rw [wq]
    exact qU
  have vc : ContinuousOn v B := F.continuousOn.comp (wc.mono inter_subset_left)
    (fun _ Y=>UF Y.2)
  let C := B∩v⁻¹' e.target
  have Co : IsOpen C := vc.isOpen_inter_preimage Bo (isOpen_extChartAt_target m)
  have qC : q.2∈C := by
    refine ⟨qB,?_⟩
    change v q.2∈e.target
    rw [vq]
    exact e.map_source dom
  have jc : ContinuousOn j C := (continuousOn_extChartAt_symm m).comp
    (vc.mono inter_subset_left) inter_subset_right
  obtain ⟨L,LR,Lo,pL⟩ := mem_nhds_iff.mp germ
  let T : Set M := (Subtype.val : H.outside→M) '' L
  have To : IsOpen T := H.actualOutside_isOpen.isOpenMap_subtype_val L Lo
  have pT : p.val∈T := ⟨p,pL,rfl⟩
  let C' := C∩j⁻¹' T
  have C'o : IsOpen C' := jc.isOpen_inter_preimage Co To
  have qC' : q.2∈C' := by
    refine ⟨qC,?_⟩
    change j q.2∈T
    rw [jq]
    exact pT
  obtain ⟨r,rp,Br⟩ := Metric.mem_nhds_iff.mp (C'o.mem_nhds qC')
  let b := ball q.2 r
  let f (z : b) : H.outside := ⟨j z.val,by
    obtain ⟨u,_,E⟩ := (Br z.property).2
    exact E ▸ u.property⟩
  have fc₀ : Continuous (fun y : b=>j y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (jc.mono (fun _ Y=>(Br Y).1))
  have fc : Continuous f := fc₀.subtype_mk _
  let _ : PreconnectedSpace b := isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  have K : range f⊆G := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨u,Y,E⟩ := (Br y.property).2
    have eq : u=f y := Subtype.ext E
    have fy : f y∈L := eq ▸ Y
    have rd : F.symm (e (f y).val)=w y.val := by
      change F.symm (e (e.symm (v y.val)))=w y.val
      rw [e.right_inv (Br y.property).1.2]
      exact F.left_inv (UF (Br y.property).1.1.2)
    exact (LR fy).mpr (by rw [rd])
  have px : p∈range f := ⟨⟨q.2,mem_ball_self rp⟩,Subtype.ext jq⟩
  have keep : range f⊆connectedComponentIn G o := by
    have A' := (isPreconnected_range fc).subset_connectedComponentIn px K
    rwa [←connectedComponentIn_eq P] at A'
  have ec : ContinuousAt e p.val :=
    (continuousOn_extChartAt m).continuousAt ((isOpen_extChartAt_source m).mem_nhds dom)
  have ac : ContinuousAt (F.symm∘e) p.val :=
    (F.continuousOn_symm.continuousAt (F.open_target.mem_nhds tgt)).comp ec
  have bnear : ∀ᶠ z : H.outside in 𝓝 p,(F.symm (e z.val)).2∈b :=
    (continuous_snd.continuousAt.comp
      (ac.comp continuous_subtype_val.continuousAt)).tendsto.eventually
        (isOpen_ball.eventually_mem (mem_ball_self rp))
  have near : ∀ᶠ z in 𝓝 p,z∈connectedComponentIn G o↔z∈G := by
    filter_upwards [bnear,Lo.eventually_mem pL,
      continuous_subtype_val.continuousAt.tendsto.eventually
        ((isOpen_extChartAt_source m).eventually_mem dom),
      (ec.comp continuous_subtype_val.continuousAt).tendsto.eventually (F.open_target.eventually_mem tgt)]
      with z zb zL zE zF
    refine ⟨fun Z=>sub Z,fun Z=>keep ?_⟩
    let y : b := ⟨(F.symm (e z.val)).2,zb⟩
    have pEq : w y.val=F.symm (e z.val) := Prod.ext ((LR zL).mp Z).symm rfl
    refine ⟨y,Subtype.ext ?_⟩
    change e.symm (F (w y.val))=z.val
    rw [pEq]
    calc
      e.symm (F (F.symm (e z.val)))=e.symm (e z.val) :=
        congrArg (fun a=>e.symm a) (F.right_inv (show e z.val∈F.target from zF))
      _=z.val := e.left_inv zE
  exact ⟨ActualS1InteriorWrittenSectionGerm.congr
    ⟨m,F,U,V,D,h,dom,tgt,Uo,qU,UF,Sm,Vo,qV,VF,inv,Do,qD,Sd,zero,germ⟩ near,near⟩

theorem ActualS1InteriorWrittenSectionGerm.connectedComponent
    {H : ClassificationInput (M:=M) (S:=S)} {G : Set H.outside} {o p : H.outside}
    (A : ActualS1InteriorWrittenSectionGerm H G p) (P : p∈connectedComponentIn G o) :
    ActualS1InteriorWrittenSectionGerm H (connectedComponentIn G o) p :=
  (A.connectedComponent_with_same_local_set P).1

/-- A true smooth local source chart and its original causal coorientation.
The C¹ clock has exactly the same local zero set as the C∞ graph.
There is no use of the stationary orbit projection as a chart. -/
def ActualS1CoorientedInteriorPhysicalGerm
    (H : ClassificationInput (M:=M) (S:=S)) (G : Set H.outside) (p : H.outside) : Prop :=
  ActualS1InteriorWrittenSectionGerm H G p ∧
  ∃ (O : Set M) (d : M→ℝ),IsOpen O∧p.val∈O∧ContMDiffOn STModel RModel 1 d O∧
    (∀ y∈O,∀ v : TVec y,FutureCausal H.g H.timeDirection y v→
      (0:ℝ)<(mfderiv STModel RModel d y v : ℝ))∧
    ∀ᶠ u in 𝓝 p,u∈G↔d u.val=0

set_option maxHeartbeats 7500000 in
/-- The unchanged portion is the original cut component in
the original smooth embedded cut, even where the stationary
Killing direction fails to be transverse. The writer is the
actual native time box of that embedded cut. -/
theorem ClassificationInput.actualS1_same_original_old_cut_component_has_a_whole_smooth_written_graph_germ
    (H : ClassificationInput (M:=M) (S:=S)) (a p : H.outside) (P : p∈H.cutComponent a) :
    ActualS1InteriorWrittenSectionGerm H (H.cutComponent a) p := by
  obtain ⟨x,eq⟩ := connectedComponentIn_subset H.cutInExterior a P
  let m := H.cut.inclusion x
  let c := extChartAt CutModel x
  let e := extChartAt STModel m
  let f : SpaceModel→SpaceTimeModel := e∘H.cut.inclusion∘c.symm
  let v := chartForward m m (H.timeDirection m)
  let z := c x
  let B := c.target∩(H.cut.inclusion∘c.symm)⁻¹' e.source
  have zB : z∈B := (H.actualLocalCut_written_smooth x).2.1
  have Bo : IsOpen B := (H.actualLocalCut_written_smooth x).1
  have Bf : ContDiffOn ℝ ∞ f B := (H.actualLocalCut_written_smooth x).2.2
  have mE : m∈e.source := mem_extChartAt_source m
  have zE : e m∈e.target := e.map_source mE
  have zf : f z=e m := by
    change e (H.cut.inclusion (c.symm (c x)))=e m
    rw [c.left_inv (mem_extChartAt_source x)]
  obtain ⟨F,qF,Fq,FE,zero⟩ := H.actualS1_original_cut_native_room_reads_whole_cut x
  let B₁ := (Prod.snd : ℝ×SpaceModel→SpaceModel) ⁻¹' B
  let Fo := F.restrOpen B₁ (Bo.preimage continuous_snd)
  let q : ℝ×SpaceModel := (0,z)
  have qFo : q∈Fo.source := ⟨qF,zB⟩
  have written (u : ℝ×SpaceModel) (U : u∈Fo.source) :
      Fo u=u.1 • v+f u.2 := FE U.1
  have whole : ContDiffOn ℝ ∞ Fo Fo.source := by
    intro u U
    have S : ContDiffAt ℝ ∞ (fun b : ℝ×SpaceModel=>b.1 • v+f b.2) u :=
      (contDiff_fst.smul contDiff_const).contDiffAt.add
        ((Bf.contDiffAt (Bo.mem_nhds U.2)).comp _ contDiffAt_snd)
    exact (S.congr_of_eventuallyEq
      ((Fo.open_source.eventually_mem U).mono (fun _ Y=>written _ Y))).contDiffWithinAt
  let J := fderiv ℝ f z
  let L₁ : ℝ→L[ℝ]SpaceTimeModel := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L := L₁.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)+
    J.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have Df : HasFDerivAt f J z :=
    ((Bf.contDiffAt (Bo.mem_nhds zB)).differentiableAt (by simp)).hasFDerivAt
  have d₁ : HasFDerivAt (fun u : ℝ×SpaceModel=>u.1 • v+f u.2) L q :=
    (L₁.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt).add
      (Df.comp q (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt)
  have der : HasFDerivAt Fo L q := d₁.congr_of_eventuallyEq
    ((Fo.open_source.eventually_mem qFo).mono (fun _ Y=>written _ Y))
  let g := chartB (coordTensor H.g m) (e m)
  have sp (w : SpaceModel) (W : w≠0) : 0<g (J w) (J w) := by
    have R := H.actualS1_original_old_cut_native_tangent_is_spacelike_on_whole_chart x z zB.1 zB.2 w W
    change 0<chartB (coordTensor H.g m) (f z) (J w) (J w) at R
    rw [zf] at R
    exact R
  have g0 : g 0 0=0 := by change (chartB (coordTensor H.g m) (e m) 0) 0=0; rw [map_zero]
  have vT : g v v<0 := by
    have R := (actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction m (Subset.refl (e.target))).time (e m) zE
    have E : writtenTime H.timeDirection m (e m)=v := by
      change chartForward m (e.symm (e m)) (H.timeDirection (e.symm (e m)))=v
      rw [e.left_inv mE]
    rwa [E] at R
  have Ji : Injective J := by
    intro u w E
    by_contra N
    have t := sp (u-w) (sub_ne_zero.mpr N)
    have k : J (u-w)=0 := by rw [map_sub,E,sub_self]
    rw [k,g0] at t
    exact (lt_irrefl _ t)
  have vJ : v∉LinearMap.range J.toLinearMap := by
    rintro ⟨u,E⟩
    change J u=v at E
    by_cases Z : u=0
    · rw [Z,map_zero] at E
      rw [←E,g0] at vT
      exact lt_irrefl _ vT
    · have t := sp u Z
      rw [E] at t
      exact not_lt_of_ge t.le vT
  have Li := actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet J v Ji vJ L (fun _=>rfl)
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  let T : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨Li,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp Li⟩).toContinuousLinearEquiv
  obtain ⟨V,Vo,qV,Vsub,inv,_⟩ :=
    actualS1_true_native_product_has_one_smaller_wholly_smooth_inverse_room_and_full_jet_throughout
      Fo q qFo whole T der dim
  have point : m=p.val := eq
  have pE : p.val∈e.source := point ▸ mE
  have qpd : Fo q=e p.val := by rw [←point]; exact Fq
  have tgt : e p.val∈Fo.target := qpd ▸ Fo.map_source qFo
  have Q : Fo.symm (e p.val)=q := by rw [←qpd,Fo.left_inv qFo]
  have near := H.actualS1_distinguished_cut_component_same_native_germ a p P
  have form : ∀ᶠ y in 𝓝 p,y.val∈range H.cut.inclusion↔(Fo.symm (e y.val)).1=0 := by
    have nearM : ∀ᶠ y in 𝓝 p.val,(y∈range H.cut.inclusion ↔(F.symm (e y)).1=0) := point ▸ zero.mono (fun _ Y=>Y.2)
    exact continuous_subtype_val.continuousAt.tendsto.eventually nearM
  refine ⟨m,Fo,Fo.source,V,univ,fun _=>0,pE,tgt,Fo.open_source,?_,Subset.rfl,whole,
    Vo,?_,Vsub,inv,isOpen_univ,mem_univ _,contDiffOn_const,?_,?_⟩
  · rw [Q]; exact qFo
  · rw [Q]; exact qV
  · rw [Q]
  · filter_upwards [near,form] with _ Y F
    exact Y.trans F

end
end EMClassification
#print axioms EMClassification.ActualS1InteriorWrittenSectionGerm.congr
#print axioms EMClassification.ActualS1InteriorWrittenSectionGerm.connectedComponent
#print axioms EMClassification.ActualS1InteriorWrittenSectionGerm.connectedComponent_with_same_local_set
#print axioms EMClassification.ClassificationInput.actualS1_same_original_old_cut_component_has_a_whole_smooth_written_graph_germ
