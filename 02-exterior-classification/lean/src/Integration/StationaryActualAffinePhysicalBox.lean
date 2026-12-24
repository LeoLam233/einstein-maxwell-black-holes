import integration_tod3.StationaryActualAffineProductSmooth
import integration_tod3.StationaryActualAffineChartTensor

/-! Produce an actual stationary written chart at any selected point
of the original DOC. The graph coordinates are read from the proven
smooth affine product, and their inverse is verified on the original
ambient chart. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ActualAffinePhysicalBox (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) where
  q : SpaceModel
  radius : ℝ
  radius_pos : 0<radius
  read : SpaceTimeModel→H.actualOutsideOpen
  center : read (actualAxisRepack.symm (0,q)) = p
  smooth : ContMDiffOn STModel STModel ∞ read (actualAffineTimeCell q radius)
  physical : ∀ y∈actualAffineTimeCell q radius,(read y).val∈(extChartAt STModel p.val).source
  shift : ∀ y t,(read (y+t • eAxis 0)).val=H.flow.eval t (read y).val
  unit : ∀ y∈actualAffineTimeCell q radius,
    IsUnit (actualChartJacobian (fun z=>extChartAt STModel p.val (read z).val) y).det

set_option maxHeartbeats 1200000 in
theorem actual_make_affine_physical_box
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    Nonempty (ActualAffinePhysicalBox H p) := by
  classical
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨_,_,E,hE,hEi,_,flow⟩ := H.actualSmoothAffineProduct
  let p₀ : N := p
  let q : Q := (E p₀).2
  let t : ℝ := (E p₀).1
  let c := extChartAt CutModel q
  let a := extChartAt STModel p.val
  let z₀ := actualAxisRepack.symm (0,c q)
  let read := actualAffineProductRead E q t
  let write := actualAffineProductWrite E q t
  let rV : SpaceTimeModel→M := fun y=>(read y).val
  let f : SpaceTimeModel→SpaceTimeModel := fun y=>a (rV y)
  let A : Set SpaceTimeModel := (fun y=>(actualAxisRepack y).2) ⁻¹' c.target
  have Ao : IsOpen A := (isOpen_extChartAt_target q).preimage
    (continuous_snd.comp actualAxisRepack.continuous)
  have cz : q∈c.source := mem_extChartAt_source q
  have az : p.val∈a.source := mem_extChartAt_source p.val
  have ZA : z₀∈A := by
    change (actualAxisRepack (actualAxisRepack.symm (0,c q))).2∈c.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact c.map_source cz
  have pWrite : write p₀=z₀ := by
    unfold write actualAffineProductWrite z₀ t q
    simp only [sub_self]
    rfl
  have zRead : read z₀=p := pWrite ▸ actual_affineProduct_readWrite E q t p₀ cz
  have rSmooth : ContMDiffOn STModel STModel ∞ read A :=
    actual_affineProduct_read_smooth E hEi q t A (fun _ h=>h)
  have vSmooth : ContMDiffOn STModel STModel ∞ rV A :=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).comp_contMDiffOn rSmooth
  let W := A ∩ rV ⁻¹' a.source
  have Wo : IsOpen W := vSmooth.continuousOn.isOpen_inter_preimage Ao (isOpen_extChartAt_source p.val)
  have ZW : z₀∈W := ⟨ZA,by change (read z₀).val∈a.source; rw [zRead]; exact az⟩
  obtain ⟨r,rp,rW⟩ := actual_affineProduct_small_cell (c q) W Wo ZW
  let V := actualAffineTimeCell (c q) r
  have Vo : IsOpen V := (actual_affineTimeCell_geometry (c q) r rp).1
  have inSource (y : SpaceTimeModel) (hy : y∈V) : rV y∈a.source := (rW hy).2
  have fSmoothM : ContMDiffOn STModel STModel ∞ f V :=
    contMDiffOn_extChartAt.comp (vSmooth.mono (fun y hy=>(rW hy).1)) (fun y hy=>by
      change rV y∈(chartAt SpaceTimeModel p.val).source
      have k : rV y∈(extChartAt STModel p.val).source := inSource y hy
      simpa only [extChartAt_source] using k)
  have fSmooth : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.mp fSmoothM
  let B : Set N := (fun w=>(E w).2) ⁻¹' c.source
  have Bo : IsOpen B := (isOpen_extChartAt_source q).preimage
    (continuous_snd.comp hE.continuous)
  have wSmooth : ContMDiffOn STModel STModel ∞ write B :=
    actual_affineProduct_write_smooth E hE q t B (fun _ h=>h)
  let D : TopologicalSpace.Opens SpaceTimeModel :=
    ⟨a.target ∩ a.symm ⁻¹' H.outside,
      (continuousOn_extChartAt_symm p.val).isOpen_inter_preimage
        (isOpen_extChartAt_target p.val) H.actualOutside_isOpen⟩
  let oldRead : D→N := fun z=>⟨a.symm z.val,z.property.2⟩
  have oldSmooth : ContMDiff STModel STModel ∞ oldRead := by
    apply (ContMDiff.subtypeVal_comp_iff N _).mp
    change ContMDiff STModel STModel ∞ (fun z : D=>a.symm z.val)
    have hOld : ContMDiffOn STModel STModel ∞ a.symm a.target := contMDiffOn_extChartAt_symm p.val
    exact hOld.comp_contMDiff (contMDiff_subtype_val (I:=STModel) (U:=D))
      (fun z=>z.property.1)
  let extendWrite : SpaceTimeModel→SpaceTimeModel :=
    fun x=>if hx : x∈D then write (oldRead ⟨x,hx⟩) else 0
  have readB (y : SpaceTimeModel) (hy : y∈V) : read y∈B := by
    change (E (read y)).2∈c.source
    unfold read actualAffineProductRead
    rw [Equiv.apply_symm_apply]
    exact c.map_target ((rW hy).1)
  have oldMember (y : SpaceTimeModel) (hy : y∈V) : f y∈D := by
    exact ⟨a.map_source (inSource y hy),by
      change a.symm (a (rV y))∈H.outside
      rw [a.left_inv (inSource y hy)]
      exact (read y).property⟩
  have oldExact (y : SpaceTimeModel) (hy : y∈V) :
      oldRead ⟨f y,oldMember y hy⟩=read y := by
    apply Subtype.ext
    exact a.left_inv (inSource y hy)
  refine ⟨⟨c q,r,rp,read,zRead,rSmooth.mono (fun _ hy=>(rW hy).1),inSource,?_,?_⟩⟩
  · exact actual_affineProduct_stationary_parameter H E flow q t
  · intro y hy
    have wAt : ContMDiffAt STModel STModel ∞ write (read y) :=
      (wSmooth (read y) (readB y hy)).contMDiffAt (Bo.mem_nhds (readB y hy))
    have agr : (fun z : D=>extendWrite z.val)=(fun z : D=>write (oldRead z)) := by
      funext z
      exact dite_eq_left z.property
    have wAt' : ContMDiffAt STModel STModel ∞ write (oldRead ⟨f y,oldMember y hy⟩) := by
      rw [oldExact y hy]
      exact wAt
    have extSub : ContMDiffAt STModel STModel ∞ (fun z : D=>extendWrite z.val)
        ⟨f y,oldMember y hy⟩ := by
      rw [agr]
      exact wAt'.comp _ oldSmooth.contMDiffAt
    have Ext : ContMDiffAt STModel STModel ∞ extendWrite (f y) :=
      (contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=D) (f:=extendWrite)).mp extSub
    have inv : (fun x=>extendWrite (f x)) =ᶠ[𝓝 y] id := by
      have H : ∀ᶠ x in 𝓝 y,x∈V := Vo.mem_nhds hy
      filter_upwards [H] with x hx
      have wd : extendWrite (f x)=write (oldRead ⟨f x,oldMember x hx⟩) := dite_eq_left (oldMember x hx)
      rw [wd,oldExact x hx]
      exact actual_affineProduct_writeRead E q t x (rW hx).1
    exact actual_chartJacobian_unit_of_local_inverse f extendWrite y
      ((fSmooth.contDiffAt (Vo.mem_nhds hy)).differentiableAt (by simp))
      ((contMDiffAt_iff_contDiffAt.mp Ext).differentiableAt (by simp)) inv

#print axioms actual_make_affine_physical_box
end
end EMClassification.Tod3.ChartCovariance

