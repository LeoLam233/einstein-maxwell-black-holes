import TOD6_OTHER_END_ACTUAL_C30R_TRANSPORT_OF_THE_ACTUAL_BALANCED_SECTION_BY_THE_COMPLETE_STATIONARY_FLOW_AND_ITS_MOVING_ANGULAR_LABELS_GIVES_AN_OPEN_IMMERSED_COLLAR_AND_THE_EXACT_ORIGINAL_QUOTIENT_PROJECTION_R2
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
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

open Topology

private theorem actual_factored_time_product_reflects_a_local_homeomorphism
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f:X→Y)
    (L:IsLocalHomeomorph (fun z:ℝ×X=>(z.1,f z.2))) : IsLocalHomeomorph f := by
  let F : ℝ×X→ℝ×Y := fun z=>(z.1,f z.2)
  have ci : Continuous (fun x:X=>((0:ℝ),x)):=continuous_const.prodMk continuous_id
  have cj : Continuous (fun y:Y=>((0:ℝ),y)):=continuous_const.prodMk continuous_id
  have fc : Continuous f := continuous_snd.comp (L.continuous.comp ci)
  have fo : IsOpenMap f := by
    intro V Vo
    have eq : f '' V = (fun y:Y=>((0:ℝ),y)) ⁻¹' (F '' ((univ:Set ℝ) ×ˢ V)) := by
      ext y
      constructor
      · rintro ⟨x,xV,rfl⟩
        exact ⟨(0,x),⟨mem_univ _,xV⟩,rfl⟩
      · rintro ⟨x,xV,e⟩
        exact ⟨x.2,xV.2,congrArg Prod.snd e⟩
    rw [eq]
    exact (L.isOpenMap _ (isOpen_univ.prod Vo)).preimage cj
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,Uo,Ux,inj⟩:=L.isLocallyInjective ((0:ℝ),x)
  let V:Set X:=(fun y:X=>((0:ℝ),y)) ⁻¹' U
  have vo : IsOpen V:=Uo.preimage ci
  refine ⟨V,vo.mem_nhds Ux,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ?_⟩
  refine ⟨fc.comp continuous_subtype_val,?_,fo.comp vo.isOpenMap_subtype_val⟩
  intro u v e
  apply Subtype.ext
  have eq : (0,u.val)=((0:ℝ),v.val) := inj u.property v.property (Prod.ext rfl e)
  exact congrArg Prod.snd eq

/-- C30R 2410–2465: neither a preset local chart for the quotient reference
nor a root-count identification is needed.  Every preimage of an actual
spacetime event is exactly one point of that orbit's spatial collar fibre,
with time forced by the original affine Killing clock. -/
theorem ClassificationInput.other_end_actual_the_same_balanced_section_and_its_full_stationary_tube_have_the_same_actual_orbit_multiplicities_and_the_spatial_projection_is_locally_invertible
    (H : ClassificationInput (M:=M) (S:=S))
    {R C : Type*} [TopologicalSpace R] [TopologicalSpace C]
    (P : StationaryFlow C) (Pc : Continuous (fun a:ℝ×C=>P.eval a.1 a.2))
    (i : R×C→H.actualOutsideOpen) :
    let π:=H.actualOrbitProjection
    let b:R×C→OrbitSpace H.flow H.outside:=π∘i
    let J:ℝ×(R×C)→H.actualOutsideOpen := fun z=>
      restrictedOrbitFlow H.flow H.outside (fun s _ hp=>H.outside_stationary s hp)
        z.1 (i (z.2.1,P.eval (-z.1) z.2.2))
    IsLocalHomeomorphOn (fun z=>(J z).val) {z|z.1=0} →
    IsLocalHomeomorph b ∧ ∃ u:H.actualOutsideOpen→ℝ,ContMDiff STModel RModel ∞ u ∧
      ∀ q:H.actualOutsideOpen,∃ e:↥{z|J z=q} ≃ₜ ↥{w|b w=π q},
        (∀ z,(e z).val=(z.val.2.1,P.eval (-z.val.1) z.val.2.2)) ∧
        (∀ w,(e.symm w).val=(u q-u (i w.val),w.val.1,P.eval (u q-u (i w.val)) w.val.2)) := by
  classical
  intro π b J local₀
  let Q:=OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤:ENat):WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨u,uS,e,eC,eS,coord,flow⟩:=H.actualSmoothAffineProduct
  let E : H.actualOutsideOpen ≃ₜ ℝ×Q :=
    {toEquiv:=e,continuous_toFun:=eC.continuous,continuous_invFun:=eS.continuous}
  have pc (s:ℝ) : Continuous (P.eval s) := Pc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨L,_,_,_,_,_,_,_⟩ :=
    H.other_end_actual_the_balanced_physical_section_has_one_full_stationary_collar_and_its_true_quotient_graph_formula
      P pc i local₀
  have jl : IsLocalHomeomorph J := by
    have cl : IsLocalHomeomorph ((Subtype.val:H.actualOutsideOpen→M)∘J):=L
    exact cl.of_comp H.actualOutsideOpen.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (cl.continuous.subtype_mk _)
  have zero : (fun w:R×C=>J (0,w))=i := by
    funext w
    apply Subtype.ext
    change H.flow.eval 0 (i (w.1,P.eval (-0) w.2)).val=(i w).val
    rw [neg_zero,P.zero,H.flow.zero]
  have iC : Continuous i := zero ▸ jl.continuous.comp (continuous_const.prodMk continuous_id)
  let angle : (ℝ×(R×C)) ≃ₜ ℝ×(R×C) :=
    {toFun:=fun z=>(z.1,z.2.1,P.eval (-z.1) z.2.2)
     invFun:=fun z=>(z.1,z.2.1,P.eval z.1 z.2.2)
     left_inv:=by rintro ⟨t,r,y⟩;simp [←P.add,P.zero]
     right_inv:=by rintro ⟨t,r,y⟩;simp [←P.add,P.zero]
     continuous_toFun:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
       (Pc.comp (continuous_fst.neg.prodMk (continuous_snd.comp continuous_snd))))
     continuous_invFun:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
       (Pc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))}
  have uc : Continuous (fun z:ℝ×(R×C)=>u (i z.2)) :=
    uS.continuous.comp (iC.comp continuous_snd)
  let clk : (ℝ×(R×C)) ≃ₜ ℝ×(R×C) :=
    {toFun:=fun z=>(z.1+u (i z.2),z.2)
     invFun:=fun z=>(z.1-u (i z.2),z.2)
     left_inv:=by intro z;ext <;> simp
     right_inv:=by intro z;ext <;> simp
     continuous_toFun:=(continuous_fst.add uc).prodMk continuous_snd
     continuous_invFun:=(continuous_fst.sub uc).prodMk continuous_snd}
  let D:=angle.trans clk
  let B:ℝ×(R×C)→ℝ×Q:=fun z=>(z.1,b z.2)
  have align (z:ℝ×(R×C)) : E (J z)=B (D z) := by
    let v:=i (z.2.1,P.eval (-z.1) z.2.2)
    have vp : v.val=H.flow.eval (u v) (e.symm (0,π v)).val := by
      have y:=flow (u v) (π v)
      rw [←coord v,e.symm_apply_apply] at y
      exact y
    have Jv : (e.symm (z.1+u v,π v)).val=(J z).val := by
      rw [flow,H.flow.add,←vp]
      rfl
    have JJ:e.symm (z.1+u v,π v)=J z:=Subtype.ext Jv
    change e (J z)=(z.1+u v,π v)
    rw [←JJ,e.apply_symm_apply]
  have BL : IsLocalHomeomorph B := by
    have l:=(E.isLocalHomeomorph.comp jl).comp D.symm.isLocalHomeomorph
    have eq : (E ∘ J) ∘ D.symm=B := by
      funext z
      exact (align (D.symm z)).trans (congrArg B (D.apply_symm_apply z))
    rwa [eq] at l
  refine ⟨actual_factored_time_product_reflects_a_local_homeomorphism b BL,u,uS,?_⟩
  intro q
  let Z:Set (ℝ×(R×C)):={z|J z=q}
  let V:Set (R×C):={w|b w=π q}
  have instant (z:Z): B (D z.val)=(u q,π q) :=
    (align z.val).symm.trans ((congrArg E z.property).trans (coord q))
  let take (z:Z):↥V:=⟨(D z.val).2,congrArg Prod.snd (instant z)⟩
  have after (w:V):J (D.symm (u q,w.val))=q := by
    apply E.injective
    rw [align,D.apply_symm_apply]
    have pair : (u q,b w.val)=(u q,π q) := congrArg (fun j:Q=>(u q,j)) (show b w.val=π q from w.property)
    exact pair.trans (coord q).symm
  let put (w:V):Z:=⟨D.symm (u q,w.val),after w⟩
  have PZ (z:Z):put (take z)=z := by
    apply Subtype.ext
    change D.symm (u q,(D z.val).2)=z.val
    rw [←(show (D z.val).1=u q from congrArg Prod.fst (instant z))]
    exact D.symm_apply_apply _
  have PV (w:V):take (put w)=w := by
    apply Subtype.ext
    change (D (D.symm (u q,w.val))).2=w.val
    rw [D.apply_symm_apply]
  let m : Z≃ₜV :=
    { toFun := take
      invFun := put
      left_inv := PZ
      right_inv := PV
      continuous_toFun := (continuous_snd.comp (D.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (D.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _ }
  exact ⟨m,fun _=>rfl,fun _=>rfl⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_same_balanced_section_and_its_full_stationary_tube_have_the_same_actual_orbit_multiplicities_and_the_spatial_projection_is_locally_invertible
