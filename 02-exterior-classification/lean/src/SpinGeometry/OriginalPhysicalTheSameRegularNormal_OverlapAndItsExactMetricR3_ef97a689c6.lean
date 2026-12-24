import integration_tod3.SpinActualOneOriginalMetricAndItsGenuineCrossingsConstructTheWholePhysicalDouble

/-! A finite physical crossing keeps its one actual regular normal
column and its common corotating angular label. Smooth comparison of
the two three-dimensional chart coordinates is then a product fact.
Their Gram relation extends from the original open side to the same
seam by the actual short normal line through the chart center. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem the_two_actual_signed_graph_rooms_with_the_same_regular_normal_and_corotating_labels_have_the_true_smooth_product_transition
    (T : SpaceModel≃L[ℝ] (ℝ×Z))
    (A B : ActualSpinMetricDoubleRoom X) (P Q : OpenPartialHomeomorph Y Z)
    (r : X→ℝ) (angle : X→Y)
    (left : ∀x∈A.chart.source,angle x∈P.source ∧ T (A.chart x)=(r x,P (angle x)))
    (right : ∀x∈B.chart.source,angle x∈Q.source ∧ T (B.chart x)=(r x,Q (angle x)))
    (smooth : ∀y∈P.target∩P.symm ⁻¹' Q.source,ContDiffAt ℝ ∞ (Q ∘ P.symm) y)
    (x : X) (hx : x∈A.chart.source) (hy : x∈B.chart.source) :
    ContDiffAt ℝ ∞ (B.chart ∘ A.chart.symm) (A.chart x) := by
  let O := A.chart.target∩A.chart.symm ⁻¹' B.chart.source
  have Oo : IsOpen O :=
    A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target B.chart.open_source
  have ox : A.chart x∈O := by
    refine ⟨A.chart.map_source hx,?_⟩
    change A.chart.symm (A.chart x)∈B.chart.source
    rw [A.chart.left_inv hx]
    exact hy
  let F : SpaceModel→SpaceModel := fun z=>
    T.symm ((T z).1,(Q ∘ P.symm) (T z).2)
  have same : F=ᶠ[𝓝 (A.chart x)] (B.chart ∘ A.chart.symm) := by
    filter_upwards [Oo.mem_nhds ox] with z hz
    let a := A.chart.symm z
    have ha : a∈A.chart.source := A.chart.map_target hz.1
    have hb : a∈B.chart.source := hz.2
    obtain ⟨hp,readP⟩ := left a ha
    obtain ⟨_,readQ⟩ := right a hb
    have ra : A.chart a=z := A.chart.right_inv hz.1
    have read : T z=(r a,P (angle a)) := ra ▸ readP
    apply T.injective
    change T (T.symm ((T z).1,(Q ∘ P.symm) (T z).2))=T (B.chart a)
    rw [T.apply_symm_apply,read,readQ]
    change (r a,Q (P.symm (P (angle a))))=(r a,Q (angle a))
    rw [P.left_inv hp]
  have ha : (T (A.chart x)).2=P (angle x) := congrArg Prod.snd (left x hx).2
  have sx : (T (A.chart x)).2∈P.target∩P.symm ⁻¹' Q.source := by
    rw [ha]
    refine ⟨P.map_source (left x hx).1,?_⟩
    change P.symm (P (angle x))∈Q.source
    rw [P.left_inv (left x hx).1]
    exact (right x hy).1
  have fst : ContDiffAt ℝ ∞ (fun z : SpaceModel=>(T z).1) (A.chart x) :=
    (contDiff_fst.comp T.contDiff).contDiffAt
  have snd : ContDiffAt ℝ ∞ (fun z : SpaceModel=>(T z).2) (A.chart x) :=
    (contDiff_snd.comp T.contDiff).contDiffAt
  have ang : ContDiffAt ℝ ∞ ((Q ∘ P.symm) ∘ (fun z : SpaceModel=>(T z).2)) (A.chart x) :=
    (smooth _ sx).comp (f:=fun z : SpaceModel=>(T z).2) (A.chart x) snd
  have diff : ContDiffAt ℝ ∞ F (A.chart x) :=
    T.symm.contDiff.contDiffAt.comp (A.chart x) (fst.prodMk ang)
  exact diff.congr_of_eventuallyEq same.symm

theorem the_same_actual_signed_spatial_chart_gram_relation_extends_from_nonzero_normal_to_its_original_finite_seam
    (T : SpaceModel≃L[ℝ] (ℝ×Z))
    (A B : ActualSpinMetricDoubleRoom X) (r : X→ℝ)
    (read : ∀x∈A.chart.source,(T (A.chart x)).1=r x)
    (smooth : ∀x,x∈A.chart.source→x∈B.chart.source→
      ContDiffAt ℝ ∞ (B.chart ∘ A.chart.symm) (A.chart x))
    (physical : ∀x,x∈A.chart.source→x∈B.chart.source→ r x≠0→
      A.gram (A.chart x)=actualNativeSpatialMetricPull B.gram (B.chart ∘ A.chart.symm) (A.chart x)) :
    ∀x,x∈A.chart.source→x∈B.chart.source→A.compatibleAt B x := by
  intro x xa xb
  let F := B.chart ∘ A.chart.symm
  let y := A.chart x
  have f : ContDiffAt ℝ ∞ F y := smooth x xa xb
  refine ⟨f,?_⟩
  by_cases rz : r x=0
  · let z := (T y).2
    let ell (t : ℝ) := T.symm (t,z)
    let p (t : ℝ) := A.chart.symm (ell t)
    have ell0 : ell 0=y := by
      have e : (0,z)=T y := Prod.ext ((read x xa).trans rz).symm rfl
      change T.symm (0,z)=y
      rw [e,T.symm_apply_apply]
    have p0 : p 0=x := by
      change A.chart.symm (ell 0)=x
      rw [ell0,A.chart.left_inv xa]
    have ec : Continuous ell := T.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have ellc : ContinuousAt ell (0:ℝ) := ec.continuousAt
    have yc : y∈A.chart.target := A.chart.map_source xa
    have pc : ContinuousAt p (0:ℝ) := by
      have ca := (A.chart.symm.continuousOn y yc).continuousAt (A.chart.open_target.mem_nhds yc)
      have ca' : ContinuousAt A.chart.symm (ell 0) := ell0.symm ▸ ca
      exact ca'.comp ellc
    have pt : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 x) := by
      rw [←p0]
      exact pc.tendsto.mono_left nhdsWithin_le_nhds
    have et : ∀ᶠ t in 𝓝[>] (0:ℝ),ell t∈A.chart.target := by
      have e : ell 0∈A.chart.target := ell0.symm ▸ yc
      exact (ellc.tendsto.mono_left nhdsWithin_le_nhds).eventually (A.chart.open_target.mem_nhds e)
    have ep : ∀ᶠ t in 𝓝[>] (0:ℝ),p t∈A.chart.source∩B.chart.source :=
      pt.eventually ((A.chart.open_source.inter B.chart.open_source).mem_nhds ⟨xa,xb⟩)
    have ft : F y=B.chart x := congrArg B.chart (A.chart.left_inv xa)
    have fy : F y∈B.chart.target := ft.symm ▸ B.chart.map_source xb
    have ac : ContinuousAt A.chart x :=
      (A.chart.continuousOn x xa).continuousAt (A.chart.open_source.mem_nhds xa)
    have dc : ContinuousAt (fderiv ℝ F) y := f.continuousAt_fderiv (by simp)
    have gc : ContinuousAt (fun u=>B.gram (F u)) y := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      exact (((B.smooth i j).continuousOn (F y) fy).continuousAt (B.chart.open_target.mem_nhds fy)).comp f.continuousAt
    ext i j
    let l (v : X) := A.gram (A.chart v) i j
    let m (v : X) := actualNativeSpatialMetricPull B.gram F (A.chart v) i j
    have lc : ContinuousAt l x := by
      change ContinuousAt (fun v=>A.gram (A.chart v) i j) x
      exact (((A.smooth i j).continuousOn y yc).continuousAt (A.chart.open_target.mem_nhds yc)).comp ac
    have J (k : Ix3) : ContinuousAt (fun u=>fderiv ℝ F u (endUnitAxis k)) y :=
      dc.clm_apply continuousAt_const
    have eval : Continuous (fun q : SpinRealMatrix×(SpaceModel×SpaceModel)=>
        endMatrixPair q.1 q.2.1 q.2.2) := by
      unfold endMatrixPair
      fun_prop
    have mc : ContinuousAt m x := by
      change ContinuousAt (fun v=>actualNativeSpatialMetricPull B.gram F (A.chart v) i j) x
      simp only [actual_native_spatial_pull_reads_true_metric_pair]
      exact (eval.continuousAt.comp (gc.prodMk ((J i).prodMk (J j)))).comp ac
    have em : l∘p=ᶠ[𝓝[>] (0:ℝ)] m∘p := by
      filter_upwards [et,ep,self_mem_nhdsWithin] with t th hh ht
      have hp : T (A.chart (p t))=T (ell t) :=
        congrArg T (A.chart.right_inv th)
      have ht' : r (p t)=t := by
        have e := congrArg Prod.fst hp
        have rt := read (p t) hh.1
        change (T (A.chart (p t))).1=(T (T.symm (t,z))).1 at e
        rw [T.apply_symm_apply,rt] at e
        exact e
      have hp' : r (p t)≠0 := ht'.symm ▸ ne_of_gt (show 0<t from ht)
      exact congrArg (fun H : SpinRealMatrix=>H i j) (physical (p t) hh.1 hh.2 hp')
    exact tendsto_nhds_unique_of_eventuallyEq
      (lc.tendsto.comp pt) (mc.tendsto.comp pt) em
  · exact physical x xa xb rz


theorem the_original_positive_graph_overlaps_and_their_true_reflection_pay_the_same_actual_signed_metric_compatibility_without_copying_any_new_gram
    (T : SpaceModel≃L[ℝ] (ℝ×Z)) (A B : ActualSpinMetricDoubleRoom X)
    (r : X→ℝ) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x) (anti : ∀x,r (ρ x)= -r x)
    (read : ∀x∈A.chart.source,(T (A.chart x)).1=r x)
    (smooth : ∀x,x∈A.chart.source→x∈B.chart.source→
      ContDiffAt ℝ ∞ (B.chart ∘ A.chart.symm) (A.chart x))
    (keepA : ∀x∈A.chart.source,ρ x∈A.chart.source)
    (keepB : ∀x∈B.chart.source,ρ x∈B.chart.source)
    (refA : ∀x∈A.chart.source,A.compatibleAt (A.copy ρ) x)
    (refB : ∀x∈B.chart.source,B.compatibleAt (B.copy ρ) x)
    (positive : ∀x,x∈A.chart.source→x∈B.chart.source→0<r x→A.compatibleAt B x) :
    ∀x,x∈A.chart.source→x∈B.chart.source→A.compatibleAt B x := by
  apply the_same_actual_signed_spatial_chart_gram_relation_extends_from_nonzero_normal_to_its_original_finite_seam
    T A B r read smooth
  intro x xa xb rn
  by_cases rp : 0<r x
  · exact (positive x xa xb rp).2
  have mn : r x<0 := lt_of_le_of_ne (le_of_not_gt rp) rn
  have backp : 0<r (ρ x) := by rw [anti]; exact neg_pos.mpr mn
  have pa := keepA x xa
  have pb := keepB x xb
  have ca : x∈(A.copy ρ).chart.source := by
    rw [A.copy_source]
    exact pa
  have cb : x∈(B.copy ρ).chart.source := by
    rw [B.copy_source]
    exact pb
  have copy : (A.copy ρ).compatibleAt (B.copy ρ) x :=
    (A.compatibleAt_copy B ρ x).mpr (positive (ρ x) pa pb backp)
  have back : (B.copy ρ).compatibleAt B x :=
    (B.compatibleAt_uncopy ρ inv x).mpr (refB (ρ x) pb)
  exact (ActualSpinMetricDoubleRoom.compatibleAt_trans A (A.copy ρ) B x xa ca
    (refA x xa) (ActualSpinMetricDoubleRoom.compatibleAt_trans (A.copy ρ) (B.copy ρ) B x ca cb
      copy back)).2

#print axioms the_original_positive_graph_overlaps_and_their_true_reflection_pay_the_same_actual_signed_metric_compatibility_without_copying_any_new_gram

#print axioms the_two_actual_signed_graph_rooms_with_the_same_regular_normal_and_corotating_labels_have_the_true_smooth_product_transition
#print axioms the_same_actual_signed_spatial_chart_gram_relation_extends_from_nonzero_normal_to_its_original_finite_seam
end
end EMClassification.Tod3.SpinEnd

