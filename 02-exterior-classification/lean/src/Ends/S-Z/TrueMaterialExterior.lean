import C30RSeatEndsPositiveGaussianRoom
import C30RSeatEndsTrueUniformGaussianClock
import C30RSeatEndsWholeTruePositiveTube
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The compact original material clock sheet really produces the entire
positive stationary Gaussian collar INSIDE the same DOC; near every axis
point its negative side is not in that DOC. The original quotient map reads
the genuine material height as b(r,P_{-h(r,y)}y), allowing angular folds. -/
theorem the_compact_smooth_native_material_sheet_and_its_actual_stationary_null_normal_pay_the_whole_positive_original_DOC_its_local_opposite_side_and_the_true_reference_factorization
    {C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)(V:ℝ×C→M)
    (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(w:ℝ×C)→TVec (V w)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    let J:=fun (r:ℝ)(w:ℝ×C)=>H.actualExpBase (V w,r • N w)
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀x a,a≠0→0<γ x a a)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧
      H.g (V w) (N w) (N w)=0)→
    (∀w,0<H.g (V w) (N w) (H.timeDirection (V w)))→(∀w,V w∈H.Hplus)→
    (∀s w,H.stationaryPhase s (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2)))→
    (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
    ∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
      (∀r w,(j r w).val=J r.val w) ∧
      (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval t (j r w).val) ∧
      let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
      ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2):=by
  intro I A D J sm rank metric pos future normal past honest eq
  have side(t:ℝ)(y:C):∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1:=by
    let E:=ℝ×(ℝ×ℝ);let L:=𝓘(ℝ,E);let e:=chartAt (ℝ×ℝ) y
    let Z:=fun a:E=>(a.1,e.symm a.2);let b:=V∘Z
    let x:E:=(t,e y);let p:=b x;let c:=extChartAt STModel p
    let F:=fun a:ℝ×E=>c (J a.1 (Z a.2))
    have ey:y∈e.source:=mem_chart_source _ _
    have ex:x.2∈e.target:=e.map_source ey
    have own:=writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room H V y γ N sm rank metric pos future normal x ex
    obtain ⟨ns,⟨G,gx,gp,forward,back,gs,lr,rl⟩,d,dp,U,uo,ux,reg⟩:=original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential H V γ N t y sm rank metric pos future normal
    have nb:∀ᶠ a:ℝ×E in 𝓝 (0,x),J a.1 (Z a.2)∈c.source:=by
      filter_upwards [(isOpen_Ioo.prod uo).mem_nhds (show ((0:ℝ),x)∈Ioo (-d) d×ˢU from ⟨⟨neg_lt_zero.mpr dp,dp⟩,ux⟩)] with a ha
      exact (reg a ha).1
    have transverse:=the_native_four_dimensional_Gaussian_room_of_an_actual_material_horizon_sheet_has_its_exact_open_positive_physical_DOC_half_and_real_derivative_isomorphism_at_the_axis
      H b (fun a:E=>N (Z a)) x ((1,0):E) own.1 (Eventually.of_forall (fun a:E=>honest (Z a)))
      (own.2.2.1 _) own.2.2.2.1 (own.2.2.2.2.2.2 _) (normal (Z x)).2.2 (past (Z x))
      ns.self_of_nhds nb ⟨G.symm,back,gs.differentiableAt (by simp),rl⟩
    let write:=fun z:ℝ×(ℝ×C)=>(z.1,(z.2.1,e z.2.2))
    have map:ContinuousAt write ((0:ℝ),(t,y)):=continuousAt_fst.prodMk
        ((continuousAt_fst.comp continuousAt_snd).prodMk ((e.continuousAt ey).comp (continuousAt_snd.comp continuousAt_snd)))
    have enter:∀ᶠ a:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),a.2.2∈e.source:=
      (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ey)
    filter_upwards [map.tendsto.eventually transverse.2.2.2,enter] with z here h
    have zr:Z (write z).2=z.2:=Prod.ext rfl (e.left_inv h)
    exact zr ▸ here
  refine ⟨side,?_⟩
  obtain ⟨δ,dp,all⟩:=the_true_compact_native_clock_and_its_own_time_angle_metric_pay_a_single_uniform_positive_radius_for_every_genuine_physical_stationary_time_and_angle H P V γ N sm rank metric pos future normal eq
  have outer(y:C):∀ᶠ a:ℝ×C in 𝓝 (0,y),0<a.1→J a.1 (0,a.2)∈H.outside:=by
    let f:=fun w:ℝ×C=>(w.1,((0:ℝ),w.2))
    have cont:Continuous f:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact (cont.continuousAt.tendsto.eventually (side 0 y)).mono (fun _ h=>h.mpr)
  obtain ⟨ε,ep,_,j,read,sh,fac⟩:=the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference H P id J δ dp outer (fun r hr t w=>(all r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ w).2.2.1 t)
  exact ⟨ε,ep,j,read,sh,fac⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_compact_smooth_native_material_sheet_and_its_actual_stationary_null_normal_pay_the_whole_positive_original_DOC_its_local_opposite_side_and_the_true_reference_factorization
