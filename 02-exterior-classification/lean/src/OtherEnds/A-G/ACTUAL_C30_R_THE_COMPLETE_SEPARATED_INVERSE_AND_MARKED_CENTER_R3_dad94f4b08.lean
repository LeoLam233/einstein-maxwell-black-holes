import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_FINITE_HALF_ROOM_BELONGS_ENTIRELY_TO_THE_DISTINGUISHED_CUT_AND_ITS_SEPARATED_EDGE_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
variable [MeasurableSpace M] [BorelSpace M]

/-- Actual topology, not just connectedness, of an entire genuine finite
edge patch. The maximum of the two actual finite roots may fail to be smooth;
it is still a homeomorphic disk, and its inverse is the original screen
readout, *on the selected separated label*. -/
theorem ClassificationInput.other_end_actual_the_entire_selected_finite_edge_has_its_original_angular_disk_chart_with_its_marked_center_and_physical_inverse
    (H : ClassificationInput (M:=M) (S:=S))
    (G : Set H.outside) (Gc : IsClosed G) (t : H.outside) (tG : t∈G)
    (l : ActualS1OriginalLabel H) (K side V W : Set M)
    (P : ActualS1FiniteHalfRoom l.point K side)
    (lip : ∀ y∈ball 0 P.r,max (P.a y) (P.b y)∈Ioo (-P.τ) P.τ)
    (Vo : IsOpen V) (VE : V⊆H.outside)
    (pers : ∀ u∈P.U,∃ B : OriginalLocalExteriorBranchPair H.outside u,B.pos=V∧B.neg=W)
    (sg : V∈l.germ) (same : ∀ u∈P.U,u∈V↔u∈side)
    (graph : ∀ u : H.outside,u.val∈P.U∩V→(u∈G↔u.val∈K))
    (hit : l∈closure (actualS1OriginalInteriorLabels H (connectedComponentIn G t))) :
    let Win := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) P.U V
    let Ed := closure (actualS1OriginalInteriorLabels H (connectedComponentIn G t))∩{w | w.point∉H.outside}
    let O : Set Ed := Subtype.val ⁻¹' Win
    IsOpen O ∧ ∃ e : (↥(ball (0:LabelPlane) P.r)) ≃ₜ ↥O,
      (e ⟨0,mem_ball_self P.r_pos⟩).val.val=l ∧
      (∀ y,(e y).val.val.point=P.write (y.val,max (P.a y.val) (P.b y.val))) ∧
      (∀ q,(e.symm q).val=(P.read q.val.val.point).1) := by
  classical
  intro Win Ed O
  obtain ⟨Wo,lW,_,_,points⟩ :=
    H.actualS1_the_same_local_half_room_is_the_distinguished_component_and_gives_one_connected_open_room_of_its_separated_finite_edge
      G Gc t tG l K side V W P Vo VE pers sg same graph hit
  refine ⟨Wo.preimage continuous_subtype_val,?_⟩
  let X := ↥(ball (0:LabelPlane) P.r)
  let closedSide := closure V∩P.U
  obtain ⟨A,rd⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point
    H.outside P.U V W pers
  have pinj {u v : Win} (h : u.val.point=v.val.point) : u=v := by
    apply A.symm.injective
    exact Subtype.ext ((rd u).trans (h.trans (rd v).symm))
  let inW (q : O) : ↥Win := ⟨q.val.val,q.property⟩
  let π (q : O) : M := q.val.val.point
  have piI : Injective π := by
    intro u v h
    have q : inW u=inW v := pinj h
    have base : u.val.val=v.val.val := congrArg (fun a : ↥Win=>a.val) q
    exact Subtype.ext (Subtype.ext base)
  have inWC : Continuous inW :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have piC : Continuous π := by
    have e : π=(fun u : ↥closedSide=>u.val) ∘ A.symm ∘ inW :=
      funext (fun q=>(rd (inW q)).symm)
    rw [e]
    exact continuous_subtype_val.comp (A.symm.continuous.comp inWC)
  let m (y : X) : ℝ := max (P.a y.val) (P.b y.val)
  let c (y : X) : M := P.write (y.val,m y)
  have mC : Continuous m :=
    ((continuousOn_iff_continuous_domRestrict.mp P.roots_continuous.1)).max ((continuousOn_iff_continuous_domRestrict.mp P.roots_continuous.2))
  have cmem (y : X) : (y.val,m y)∈ball 0 P.r ×ˢ Ioo (-P.τ) P.τ := ⟨y.property,lip y.val y.property⟩
  have cC : Continuous c :=
    (continuousOn_iff_continuous_domRestrict.mp P.continuous_write).comp
      ((continuous_subtype_val.prodMk mC).subtype_mk cmem)
  have read (y : X) : P.read (c y)=(y.val,m y) := P.left_read _ (cmem y)
  have cEdge (y : X) : c y∈(P.U∩closure (K∩side))\side := by
    rw [P.exact_edge]
    exact ⟨y.val,y.property,rfl⟩
  have cov (y : X) : ∃ q : O, π q=c y := by
    obtain ⟨u,Uw,eq⟩ := points.symm ▸ cEdge y
    exact ⟨⟨⟨u,Uw.2⟩,Uw.1⟩,eq⟩
  let lift (y : X) : O := (cov y).choose
  have lp (y : X) : π (lift y)=c y := (cov y).choose_spec
  have lval (y : X) : c y∈closedSide :=
    ((rd (inW (lift y))).trans (lp y)) ▸ (A.symm (inW (lift y))).property
  let c' (y : X) : ↥closedSide := ⟨c y,lval y⟩
  have lc (y : X) : inW (lift y)=A (c' y) := by
    apply A.symm.injective
    rw [A.symm_apply_apply]
    exact Subtype.ext ((rd _).trans (lp y))
  have LC : Continuous lift := by
    have eq : (fun y : X=>(lift y).val.val)=(fun y : X=>(A (c' y)).val) :=
      funext (fun y=>congrArg Subtype.val (lc y))
    have c0 : Continuous (fun y : X=>(lift y).val.val) := by
      rw [eq]
      exact continuous_subtype_val.comp (A.continuous.comp (cC.subtype_mk _))
    exact (c0.subtype_mk (fun y=>(lift y).val.property)).subtype_mk (fun y=>(lift y).property)
  have img (q : O) : ∃ y : X, c y=π q := by
    have pE : π q∈(P.U∩closure (K∩side))\side := by
      rw [←points]
      exact ⟨q.val.val,⟨q.property,q.val.property⟩,rfl⟩
    rw [P.exact_edge] at pE
    obtain ⟨y,Y,h⟩ := pE
    exact ⟨⟨y,Y⟩,h⟩
  have rmem (q : O) : (P.read (π q)).1∈ball (0:LabelPlane) P.r := by
    obtain ⟨y,h⟩ := img q
    rw [←h,read]
    exact y.property
  let inv (q : O) : X := ⟨(P.read (π q)).1,rmem q⟩
  have invL (y : X) : inv (lift y)=y := by
    apply Subtype.ext
    change (P.read (π (lift y))).1=y.val
    rw [lp,read]
  have invR (q : O) : lift (inv q)=q := by
    obtain ⟨y,h⟩ := img q
    have eq : lift y=q := piI ((lp y).trans h)
    rw [←eq,invL]
  have inP (q : O) : π q∈P.U := (inW q).property.1
  have ic : Continuous inv :=
    (continuous_fst.comp ((continuousOn_iff_continuous_domRestrict.mp P.continuous_read).comp (piC.subtype_mk inP))).subtype_mk _
  let e : X ≃ₜ ↥O :=
    { toFun := lift
      invFun := inv
      left_inv := invL
      right_inv := invR
      continuous_toFun := LC
      continuous_invFun := ic }
  refine ⟨e,?_,lp,fun _=>rfl⟩
  let z : X := ⟨0,mem_ball_self P.r_pos⟩
  have zero : c z=l.point := by
    change P.write (0,max (P.a 0) (P.b 0))=l.point
    rw [P.roots_zero.1,P.roots_zero.2,max_self,P.write_center]
  exact congrArg Subtype.val (pinj (u:=inW (lift z)) (v:=(⟨l,lW⟩ : Win)) ((lp z).trans zero))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_entire_selected_finite_edge_has_its_original_angular_disk_chart_with_its_marked_center_and_physical_inverse
