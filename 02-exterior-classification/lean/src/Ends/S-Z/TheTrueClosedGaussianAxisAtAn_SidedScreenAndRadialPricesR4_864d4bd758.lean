import C30RSeatEndsSmoothFullMaterialFlight
import GEODESIC_ACTUAL_LORENTZ_NONDEGENERACY
import TOD6_HORIZON_GENERATOR_NULL_NONORTHOGONAL_SMOOTH
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => (ℝ×Ω)

/-- On the positive side n is the original B launch, NOT an extra smooth
extension over the edge: it is allowed to be arbitrary on the other side.
The metric of the angular shadow is independent of A, whereas the two
positive old radial slots are the true g_AB=1/2 and g_BB=0. At the material
origin only the nonvanishing of the genuinely attained A velocity is needed.
The signed B launch, its physical exponential, and the full inverse at that
same event are then consequences. In particular no negative-quadrant old
stationarity, no smoothness of the unscaled old N there, and no inverse
for the angular part of the tilted section are used. -/
theorem at_a_genuine_material_overlap_the_one_sided_true_logarithmic_launch_and_screen_determine_a_signed_spacetime_chart_using_the_original_B_flight
    (H:ClassificationInput (M:=M) (S:=S))(F:E₀→M)(b:Ω)
    (n:(z:E₀)→TVec (F z))(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ):
    let x:E₀:=(0,b);let p:=F x;let e:=extChartAt STModel p;let D:=fderiv ℝ (e∘F)
    let G:=fun z:E₀=>chartB (coordTensor H.g p) (e (F z))
    let k:=fun z:E₀=>D z (1,0)
    (∀ᶠ z in 𝓝 x,ContMDiffAt 𝓘(ℝ,E₀) STModel ∞ F z)→k x≠0→
    (∀u:Ω,u≠0→0<γ b u u)→
    (∀ᶠ z in 𝓝 x,0<z.1→
        (∀u v:E₀,G z (D z u) (D z v)=γ z.2 u.2 v.2) ∧
        (∀u:E₀,G z (D z u) (chartForward p (F z) (n z))=u.1/2) ∧
        G z (chartForward p (F z) (n z)) (chartForward p (F z) (n z))=0)→
    ∃W:(z:E₀)→TVec (F z),let j:=fun z:ℝ×E₀=>H.actualExpBase (F z.2,z.1 • W z.2)
      (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ (fun u=>chartForward p (F u) (W u)) z ∧ (0<z.1→W z=n z)) ∧
      (∀v:E₀,G x (k x) (D x v)=0) ∧ G x (k x) (chartForward p (F x) (W x))=1/2 ∧
      (∃U:Set (ℝ×E₀),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,j z∈e.source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E₀) STModel ∞ j z) ∧
        (∀z∈U,0<z.2.1→j z=H.actualExpBase (F z.2,z.1 • n z.2))) ∧
      ∃J:OpenPartialHomeomorph (ℝ×E₀) SpaceTimeModel,(0,x)∈J.source ∧ e (F x)∈J.target ∧
        (∀u,J u=e (j u)) ∧ J.symm (e (F x))=(0,x) ∧
        ContDiffAt ℝ ∞ J.symm (e (F x)) ∧
        (∀ᶠ z in 𝓝 ((0:ℝ),x),J.symm (e (j z))=z) ∧ ∀ᶠ w in 𝓝 (e (F x)),e (j (J.symm w))=w:=by
  classical
  intro x p e D G k sm nz pos old
  let X:=fun z:E₀=>D z (0,(1,0));let Y:=fun z:E₀=>D z (0,(0,1))
  have s₀:F x∈e.source:=mem_extChartAt_source _
  have near:∀ᶠ z in 𝓝 x,F z∈e.source:=sm.self_of_nhds.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds s₀)
  obtain ⟨O,hO,oo,ox⟩:=mem_nhds_iff.mp (sm.and near)
  have written(z:E₀)(hz:z∈O):ContDiffAt ℝ ∞ (e∘F) z:=by
    have ee:ContMDiffAt STModel STModel ∞ e (F z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using (hO hz).2)
    exact contMDiffAt_iff_contDiffAt.mp (ee.comp z (hO hz).1)
  have Bs(z:E₀)(hz:z∈O):ContDiffAt ℝ ∞ G z:=by
    have h₁ : ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (e (F z)) :=
      (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source (hO hz).2))
    exact ContDiffAt.comp (g:=chartB (coordTensor H.g p)) (f:=e∘F) z h₁ (written z hz)
  have Ds(z:E₀)(hz:z∈O)(v:E₀):ContDiffAt ℝ ∞ (fun u=>D u v) z:=
    ((written z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have sym(z:E₀)(hz:z∈O)(v w:SpaceTimeModel):G z v w=G z w v:=by
    exact chartB_symm H.g H.lorentz p _ _ _
  have line:Tendsto (fun a:ℝ=>(a,b)) (𝓝[>] 0) (𝓝 x):=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have price(u v:E₀):G x (D x u) (D x v)=γ b u.2 v.2:=by
    have lim:Tendsto (fun a:ℝ=>G (a,b) (D (a,b) u) (D (a,b) v)) (𝓝[>] 0) (𝓝 (G x (D x u) (D x v))):=
      (((Bs x ox).clm_apply (Ds x ox u)).clm_apply (Ds x ox v)).continuousAt.tendsto.comp line
    have eq:∀ᶠ a:ℝ in 𝓝[>] 0,G (a,b) (D (a,b) u) (D (a,b) v)=γ b u.2 v.2:=by
      filter_upwards [line.eventually old,(self_mem_nhdsWithin:∀ᶠ a:ℝ in 𝓝[>] 0,0<a)] with a q h
      exact (q h).1 u v
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (eq.mono fun _ h=>h.symm))
  have perp(v:E₀):G x (k x) (D x v)=0:=by simpa only [k,map_zero,ContinuousLinearMap.zero_apply] using price (1,0) v
  let u:Ω:=(1,0);let v:Ω:=(0,1)
  have ui:u≠0:=by intro z;exact one_ne_zero (congrArg Prod.fst z)
  have vi(c:ℝ):v-c • u≠0:=by intro z;have q:=congrArg Prod.snd z;change (1:ℝ)-c*0=0 at q;linarith
  have gs(A B:Ω):γ b A B=γ b B A:=(price (0,A) (0,B)).symm.trans ((sym x ox _ _).trans (price (0,B) (0,A)))
  have gram:0<horizonScreenGramDet (G x) (X x) (Y x):=by
    have s:=rayGramDet_positive_of_residual (γ b) gs pos ui vi
    change 0<G x (D x (0,u)) (D x (0,u))*G x (D x (0,v)) (D x (0,v))-(G x (D x (0,u)) (D x (0,v)))^2
    rw [price,price,price];simpa only [rayGramDet,pow_two] using s
  obtain ⟨t,tn⟩:∃t:SpaceTimeModel,G x (k x) t≠0:=by
    by_contra! bad
    have q:chartBackward p (F x) (k x)=0:=by
      apply actualLorentz_nondegenerate H.g H.lorentz
      intro a
      have b':=bad (chartForward p (F x) a)
      change chartB (coordTensor H.g p) (e (F x)) (k x) (chartForward p (F x) a)=0 at b'
      rw [chartB_read_at_source H.g p (F x) s₀,chartBackward_forward p (F x) s₀] at b'
      exact (actualMetric_symmetry H.g H.lorentz _ _ _).trans b'
    exact nz ((chartForward_backward p (F x) s₀ (k x)).symm.trans ((congrArg (chartForward p (F x)) q).trans (map_zero _)))
  let C:=fun z:E₀=>horizonGeneratorNullNonorthogonal (G z) (k z) (X z) (Y z) t
  let W:=fun z:E₀=>chartBackward p (F z) (((1/2:ℝ)) • C z)
  have pairnear:∀ᶠ z in 𝓝 x,G z (k z) t≠0:=(((Bs x ox).clm_apply (Ds x ox (1,0))).clm_apply (contDiffAt_const (c:=t))).continuousAt.eventually_ne tn
  have gramnear:∀ᶠ z in 𝓝 x,horizonScreenGramDet (G z) (X z) (Y z)≠0:=by
    have xx:=((Bs x ox).clm_apply (Ds x ox (0,(1,0)))).clm_apply (Ds x ox (0,(1,0)))
    have xy:=((Bs x ox).clm_apply (Ds x ox (0,(1,0)))).clm_apply (Ds x ox (0,(0,1)))
    have yy:=((Bs x ox).clm_apply (Ds x ox (0,(0,1)))).clm_apply (Ds x ox (0,(0,1)))
    exact ((xx.mul yy).sub (xy.pow 2)).continuousAt.eventually_ne gram.ne'
  have Fw(z:E₀)(hz:z∈O):chartForward p (F z) (W z)=(1/2:ℝ) • C z:=chartForward_backward p (F z) (hO hz).2 _
  have smoothMatch:∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ (fun y=>chartForward p (F y) (W y)) z ∧ (0<z.1→W z=n z):=by
    filter_upwards [oo.mem_nhds ox,pairnear,gramnear,old] with z oz pair gr own
    have cs:ContDiffAt ℝ ∞ C z:=horizon_generator_null_nonorthogonal_contDiffAt G k X Y (fun _=>t) (Bs z oz)
      (Ds z oz (1,0)) (Ds z oz (0,(1,0))) (Ds z oz (0,(0,1))) contDiffAt_const pair gr
    refine ⟨((contDiffAt_const (c:=(1/2:ℝ))).smul cs).congr_of_eventuallyEq (Filter.mem_of_superset (oo.mem_nhds oz) (fun y o=>Fw y o)),?_⟩
    intro h
    obtain ⟨m,f,g⟩:=own h
    have zperp(v:E₀):G z (k z) (D z v)=0:=by simpa only [k,map_zero,ContinuousLinearMap.zero_apply] using m (1,0) v
    let N:=chartForward p (F z) (n z)
    have unique:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
      (G z) (k z) (X z) (Y z) t (sym z oz) (zperp (1,0)) (zperp (0,(1,0))) (zperp (0,(0,1))) pair gr
    have q(w:E₀):G z (D z w) ((2:ℝ) • N)=w.1:=by
      rw [map_smul,smul_eq_mul];change 2*G z (D z w) (chartForward p (F z) (n z))=w.1
      rw [f];ring
    have gn:G z ((2:ℝ) • N) ((2:ℝ) • N)=0:=by
      simp only [map_smul,smul_apply,smul_eq_mul,N,g,mul_zero]
    have dc:(2:ℝ) • N=C z:=unique.2 _ (q (1,0)) (q (0,(1,0))) (q (0,(0,1))) gn
    change chartBackward p (F z) ((1/2:ℝ) • C z)=n z
    rw [←dc,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
    exact chartBackward_forward p (F z) (hO oz).2 _
  have one: G x (k x) (chartForward p (F x) (W x))=1/2:=by
    have a:=horizon_generator_null_nonorthogonal_slots (G x) (k x) (X x) (Y x) t (sym x ox)
      (perp (1,0)) (perp (0,(1,0))) (perp (0,(0,1))) tn gram.ne'
    have a₁:G x (k x) (C x)=1:=a.1
    rw [Fw x ox,map_smul,smul_eq_mul,a₁,mul_one]
  have rank:Injective (D x):=by
    apply (injective_iff_map_eq_zero (D x).toLinearMap).mpr
    rintro ⟨r,angV⟩ h
    have zz:=price (r,angV) (r,angV)
    change D x (r,angV)=0 at h
    change G x (D x (r,angV)) (D x (r,angV))=γ b angV angV at zz
    simp only [h,map_zero,ContinuousLinearMap.zero_apply] at zz
    have w:angV=0:=by by_contra z;exact (pos angV z).ne zz
    subst angV
    have rv:((r,(0:Ω)):E₀)=r • ((1,0):E₀):=by
      apply Prod.ext
      · change r=r*1;ring
      · change (0:Ω)=r • (0:Ω);rw [smul_zero]
    have z:r • k x=0:=by rw [rv,map_smul] at h;exact h
    have r0:r=0:=(smul_eq_zero.mp z).resolve_right nz
    exact Prod.ext r0 rfl
  let j:=fun z:ℝ×E₀=>H.actualExpBase (F z.2,z.1 • W z.2)
  obtain ⟨U,uo,ux,src,_,jsm⟩:=the_same_true_smooth_physical_exponential_of_the_material_screen_is_smooth_on_one_open_joint_signed_radial_and_label_room H F W x p s₀
      (by filter_upwards [sm,smoothMatch] with z h a;exact ⟨h,a.1⟩)
  obtain ⟨A,keep,ao,ax⟩:=mem_nhds_iff.mp smoothMatch
  have dim:Module.finrank ℝ (ℝ×E₀)=Module.finrank ℝ SpaceTimeModel:=by simp [SpaceTimeModel,Module.finrank_prod]
  have inv:=H.the_true_exponential_of_the_normalized_outward_null_on_a_regular_original_clock_sheet_has_an_actual_four_dimensional_local_inverse_at_its_genuine_zero_radius_points
    F W x p s₀ sm.self_of_nhds.continuousAt (written x ox) (smoothMatch.self_of_nhds).1 dim ((2:ℝ) • k x)
    rank (fun v=>by change G x ((2:ℝ) • k x) (D x v)=0;rw [map_smul,smul_apply,smul_eq_mul,perp,mul_zero])
    (by change G x ((2:ℝ) • k x) (chartForward p (F x) (W x))=1;rw [map_smul,smul_apply,smul_eq_mul,one];norm_num)
  refine ⟨W,smoothMatch,perp,one,⟨U∩Prod.snd ⁻¹' A,uo.inter (ao.preimage continuous_snd),⟨ux,ax⟩,?_,?_⟩,inv⟩
  · intro z h;exact ⟨(src z h.1).2,jsm z h.1⟩
  · intro z h ap
    exact congrArg (fun v:SpaceTimeModel=>H.actualExpBase (F z.2,z.1 • v)) ((keep h.2).2 ap)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.at_a_genuine_material_overlap_the_one_sided_true_logarithmic_launch_and_screen_determine_a_signed_spacetime_chart_using_the_original_B_flight
