import C30RSeatHorizontalTrueCoefficients
import integration_tod3.StationaryActualAffineProductSmooth
import integration_tod3.RecoveryActualGlobalSectionProductReadsNativeClockOrbitAndLapseAtEveryPoint

/-! Relate the old product writer to the actual ambient chart used by
M177. The inverse reads that same old clock and the same quotient
labels of its original physical event, not a newly selected room. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_one_actual_original_product_room_and_its_same_M177_ambient_chart_have_literal_inverse_writers_on_true_open_sets
    (D : RestActualOriginalPhysicalEndReceipt H τ) (q : C30RBase H) (z : SpaceTimeModel)
    (inRoom : c30rInsideSource H q z) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let r := c30rSourceRoom D q
    let c := extChartAt STModel (r z)
    let F := c∘r
    let B := (actualRecoveryExtendDOC H 0 (actualAffineProductWrite D.product.symm q 0))∘c.symm
    ∃ U V : Set SpaceTimeModel,
      IsOpen U ∧ IsOpen V ∧ z∈U ∧ MapsTo F U V ∧ MapsTo B V U ∧
      LeftInvOn B F U ∧ RightInvOn B F V ∧
      ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ B V ∧
      (∀ x∈U,c30rInsideSource H q x ∧ r x∈c.source) ∧ V⊆c.target := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro r c F B
  let e := extChartAt CutModel q
  let R := actualAffineProductRead D.product.symm q 0
  let W := actualAffineProductWrite D.product.symm q 0
  let S₀ : Set SpaceTimeModel := {y | c30rInsideSource H q y}
  let O : Set H.actualOutsideOpen := {p | (D.product.symm p).2∈e.source ∧ p.val∈c.source}
  let U := S₀ ∩ R ⁻¹' O
  let V := c.target ∩ c.symm ⁻¹' (Subtype.val '' O)
  have Sₒ : IsOpen S₀ := c30rInsideSourceOpen H q
  have Oₒ : IsOpen O := ((isOpen_extChartAt_source q).preimage
    (continuous_snd.comp D.productInverseSmooth.continuous)).inter
      ((isOpen_extChartAt_source (r z)).preimage continuous_subtype_val)
  have rs : ContMDiffOn STModel STModel ∞ R S₀ :=
    actual_affineProduct_read_smooth D.product.symm D.productSmooth q 0 S₀ (fun _ h=>h)
  have Uₒ : IsOpen U := rs.continuousOn.isOpen_inter_preimage Sₒ Oₒ
  have pv : IsOpen (Subtype.val '' O) := H.actualOutsideOpen.isOpen.isOpenMap_subtype_val _ Oₒ
  have cT : IsOpen c.target := isOpen_extChartAt_target (r z)
  have cI : ContMDiffOn STModel STModel ∞ c.symm c.target := contMDiffOn_extChartAt_symm (r z)
  have Vₒ : IsOpen V := cI.continuousOn.isOpen_inter_preimage cT pv
  have val (x : SpaceTimeModel) : (R x).val=r x := by
    simp only [R,r,actualAffineProductRead,c30rSourceRoom,Equiv.symm_symm,zero_add]
  have zU : z∈U := by
    refine ⟨inRoom,?_,?_⟩
    · change (D.product.symm (D.product (0+(actualAxisRepack z).1,e.symm (actualAxisRepack z).2))).2∈e.source
      rw [D.product.symm_apply_apply]
      exact e.map_target inRoom
    · change (R z).val∈c.source
      rw [val]
      exact mem_extChartAt_source (r z)
  have written (y : SpaceTimeModel) (p : H.actualOutsideOpen) (h : p.val=c.symm y) : B y=W p := by
    change actualRecoveryExtendDOC H 0 W (c.symm y)=W p
    rw [←h,actual_recovery_extended_DOC_read_on_its_physical_source H _ W p]
  have xread (p : H.actualOutsideOpen) (hp : p∈O) : R (W p)=p :=
    actual_affineProduct_readWrite D.product.symm q 0 p hp.1
  have xwrite (x : SpaceTimeModel) (hx : x∈S₀) : W (R x)=x :=
    actual_affineProduct_writeRead D.product.symm q 0 x hx
  have fU (x : SpaceTimeModel) (hx : x∈U) : c30rInsideSource H q x ∧ r x∈c.source := by
    refine ⟨hx.1,?_⟩
    have h : (R x).val∈c.source := hx.2.2
    rwa [val] at h
  have fV : MapsTo F U V := by
    intro x hx
    have hx' := (fU x hx).2
    refine ⟨c.map_source hx',R x,hx.2,?_⟩
    rw [val]
    exact (c.left_inv hx').symm
  have wU : MapsTo B V U := by
    intro y hy
    obtain ⟨p,hp,eq⟩ := hy.2
    rw [written y p eq]
    refine ⟨?_,?_⟩
    · change (actualAxisRepack (actualAxisRepack.symm (((D.product.symm p).1-0),e ((D.product.symm p).2)))).2∈e.target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact e.map_source hp.1
    · change R (W p)∈O
      rw [xread p hp]
      exact hp
  have left : LeftInvOn B F U := by
    intro x hx
    have h : (R x).val=c.symm (F x) := (val x).trans (c.left_inv (fU x hx).2).symm
    exact (written (F x) (R x) h).trans (xwrite x hx.1)
  have right : RightInvOn B F V := by
    intro y hy
    obtain ⟨p,hp,eq⟩ := hy.2
    rw [written y p eq]
    change c (r (W p))=y
    rw [←val,xread p hp,eq]
    exact c.right_inv hy.1
  have fs : ContDiffOn ℝ ∞ F U := by
    have rS : ContMDiffOn STModel STModel ∞ r U := fun x h=>
      (c30rSourceRoomSmooth D q x h.1).contMDiffWithinAt
    have fSrc : MapsTo r U (chartAt SpaceTimeModel (r z)).source := by
      intro x hx
      change r x ∈ (chartAt SpaceTimeModel (r z)).source
      simpa only [c,extChartAt_source] using (fU x hx).2
    exact contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp rS fSrc)
  have ws : ContMDiffOn STModel STModel ∞ W O :=
    actual_affineProduct_write_smooth D.product.symm D.productInverseSmooth q 0 O (fun _ h=>h.1)
  have Bsm : ContDiffOn ℝ ∞ B V := by
    apply contMDiffOn_iff_contDiffOn.mp
    intro y hy
    obtain ⟨p,hp,eq⟩ := hy.2
    have cl := (ws p hp).contMDiffAt (Oₒ.mem_nhds hp)
    have hC : ContMDiffAt STModel STModel ∞ (actualRecoveryExtendDOC H 0 W) p.val := by
      apply (contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=H.actualOutsideOpen)
        (f:=actualRecoveryExtendDOC H 0 W) (x:=p)).mp
      have same : (fun y : H.actualOutsideOpen=>actualRecoveryExtendDOC H 0 W y.val)=W :=
        funext (actual_recovery_extended_DOC_read_on_its_physical_source H 0 W)
      rwa [same]
    have ci : ContMDiffAt STModel STModel ∞ c.symm y :=
      (contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) (r z)).contMDiffAt (cT.mem_nhds hy.1)
    rw [eq] at hC
    exact (hC.comp y ci).contMDiffWithinAt
  exact ⟨U,V,Uₒ,Vₒ,zU,fV,wU,left,right,fs,Bsm,fU,inter_subset_left⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_actual_original_product_room_and_its_same_M177_ambient_chart_have_literal_inverse_writers_on_true_open_sets
