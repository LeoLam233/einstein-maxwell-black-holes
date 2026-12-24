
import TOD2_CORNER_GNC_ACTUAL_EXP_TRANSITION_EXACT_TWO_AXES_R5
import TOD2_CORNER_GNC_ACTUAL_QUADRANT_SIGN_GERM_FROM_EXACT_AXES_R3

/-! The actual short geodesic, not a Taylor approximation, is a
smooth change of completed coordinates at the edge. The same
exponential spells both axes and the cofinal open/closed quadrant. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

theorem gnc_actual_completed_true_Exp_transition_smooth_inverse_and_normal_derivative
    {G:Cov2} {O:Set E} {p:E} (A:ActualChartIVP G O p)
    (hA:∀ y∈A.U,ContDiffAt ℝ ∞ A.sol y)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ)
    (C0:0<c p) (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (C:ContDiffAt ℝ ∞ c p) (D:∀ i,ContDiffAt ℝ ∞ (d i) p) (Gd:∀ i j,ContDiffAt ℝ ∞ (g i j) p) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c d g)
    let Φ:=fun x=>A.exp (F x,W x)
    Φ p=p ∧ ContDiffAt ℝ ∞ Φ p ∧ HasFDerivAt Φ (gncActualFourQuadrantBoostCL (c p)⁻¹) p ∧
      ∃ e:OpenPartialHomeomorph E E,
        (∀ x,e x=Φ x)∧p∈e.source∧p∈e.target∧ContDiffAt ℝ ∞ e.symm p := by
  intro F W Φ
  obtain ⟨U,U0⟩:=gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex c d g p C0.ne' A0 C D Gd
  obtain ⟨F0,W0,FC,WC,FCWC⟩:=gnc_actual_true_Exp_transition_launch_jacobian
      (fun x=>(c x)⁻¹) (gncActualVertexTransitionW c d g) p (c p) A0 B0
      (C.inv C0.ne') U rfl U0
  let J := fun x=>(F x,W x)
  have jp : J p=(p,0) := Prod.ext F0 W0
  have jC : ContDiffAt ℝ ∞ J p := FC.prodMk WC
  have er : ContDiffAt ℝ ∞ A.exp (J p) := by
    rw [jp]
    exact A.actual_exp_contDiffAt_infty hA A.domain_mem
  have φC : ContDiffAt ℝ ∞ Φ p := er.comp p jC
  have he : HasFDerivAt A.exp _ (J p) := jp.symm ▸ A.exp_deriv_rest
  have hj := (FC.differentiableAt (by simp)).hasFDerivAt.prodMk (WC.differentiableAt (by simp)).hasFDerivAt
  have h := he.comp p hj
  have read : ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp
      ((fderiv ℝ F p).prod (fderiv ℝ W p))=fderiv ℝ F p+fderiv ℝ W p := by
    ext x : 1
    rfl
  rw [read,FCWC] at h
  have hp : Φ p=p := by
    change A.exp (J p)=p
    rw [jp]
    exact congrArg Prod.snd A.joint_rest
  let B:=gncActualFourQuadrantBoostEquiv (c p)⁻¹ (inv_ne_zero C0.ne')
  have hE : HasFDerivAt Φ B.toContinuousLinearMap p :=
    (gnc_actual_four_quadrant_boost_equiv_reads_same_map _ _).symm ▸ h
  let e:=φC.toOpenPartialHomeomorph Φ hE (by simp)
  refine ⟨hp,φC,h,e,fun _=>rfl,φC.mem_toOpenPartialHomeomorph_source hE (by simp),?_,?_⟩
  · rw [←hp]
    exact φC.image_mem_toOpenPartialHomeomorph_target hE (by simp)
  · rw [←hp]
    exact φC.to_localInverse hE (by simp)

theorem gnc_actual_completed_Exp_transition_true_open_and_closed_quadrants
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    {O Ω:Set E} {p:E} (openO:IsOpen O) (pO:p∈O) (openΩ:IsOpen Ω) (pΩ:p∈Ω)
    (A:ActualChartIVP (gncActualCompletedMetricMatrix κ P f h γ) O p)
    (reg:RegularSpray (gncActualCompletedMetricMatrix κ P f h γ) O)
    (hA:∀ y∈A.U,ContDiffAt ℝ ∞ A.sol y)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ)
    (C0:0<c p) (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (C:ContDiffOn ℝ ∞ c Ω) (D:∀ i,ContDiffOn ℝ ∞ (d i) Ω) (Gd:∀ i j,ContDiffOn ℝ ∞ (g i j) Ω) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c d g)
    let Φ:=fun x=>A.exp (F x,W x)
    ∀ᶠ x in 𝓝 p,
      ((0<axisRead 0 (Φ x)∧0<axisRead 1 (Φ x)) ↔ (0<axisRead 0 x∧0<axisRead 1 x)) ∧
      ((0≤axisRead 0 (Φ x)∧0≤axisRead 1 (Φ x)) ↔ (0≤axisRead 0 x∧0≤axisRead 1 x)) := by
  intro F W Φ
  have qΩ : ∀ᶠ x in 𝓝 p,x∈Ω := openΩ.mem_nhds pΩ
  have near : ∀ᶠ x in 𝓝 p, x∈Ω∧c x≠0 :=
    qΩ.and
      (((C p pΩ).continuousWithinAt.continuousAt (openΩ.mem_nhds pΩ)).eventually_ne C0.ne')
  have cC : ContDiffAt ℝ ∞ c p := (C p pΩ).contDiffAt (openΩ.mem_nhds pΩ)
  have dC (i) : ContDiffAt ℝ ∞ (d i) p := (D i p pΩ).contDiffAt (openΩ.mem_nhds pΩ)
  have gC (i j) : ContDiffAt ℝ ∞ (g i j) p := (Gd i j p pΩ).contDiffAt (openΩ.mem_nhds pΩ)
  obtain ⟨_,_,Hd,_⟩:=gnc_actual_completed_true_Exp_transition_smooth_inverse_and_normal_derivative
    A hA c d g C0 A0 B0 cC dC gC
  have axis := gnc_actual_transition_has_exact_true_axis_values κ P f h γ openO pO A reg
    c d g C0 A0 B0 cC dC gC
  obtain ⟨uC,u0⟩:=gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex c d g p C0.ne' A0 cC dC gC
  obtain ⟨F0,W0,FC,WC,_⟩:=gnc_actual_true_Exp_transition_launch_jacobian
    (fun x=>(c x)⁻¹) (gncActualVertexTransitionW c d g) p (c p) A0 B0 (cC.inv C0.ne') uC rfl u0
  have dom : ∀ᶠ x in 𝓝 p,(F x,W x)∈A.domain := by
    have j0 : (F p,W p)=(p,0) := Prod.ext F0 W0
    have H : (F p,W p)∈A.domain := j0.symm ▸ A.domain_mem
    have FC' : ContinuousAt F p := FC.continuousAt
    have WC' : ContinuousAt W p := WC.continuousAt
    exact (FC'.prodMk WC').eventually (A.domain_open.mem_nhds H)
  obtain ⟨ε,ep,V⟩:=Metric.mem_nhds_iff.mp (near.and dom)
  have pB : p∈Metric.ball p ε := Metric.mem_ball_self ep
  have PH : ContDiffOn ℝ ∞ Φ (Metric.ball p ε) := by
    intro x hx
    obtain ⟨⟨X,Cx⟩,Jx⟩:=V hx
    have CC : ContDiffAt ℝ ∞ c x := (C x X).contDiffAt (openΩ.mem_nhds X)
    have DD (i) : ContDiffAt ℝ ∞ (d i) x := (D i x X).contDiffAt (openΩ.mem_nhds X)
    have GG (i j) : ContDiffAt ℝ ∞ (g i j) x := (Gd i j x X).contDiffAt (openΩ.mem_nhds X)
    have Fc : ContDiffAt ℝ ∞ F x := by
      have K (i:Ix4) : ContDiffAt ℝ ∞ (fun z=>axisRead i z) x := (axisRead i).contDiff.contDiffAt
      exact (((K 0).smul ((CC.inv Cx).smul contDiffAt_const)).add ((K 2).smul contDiffAt_const)).add
        ((K 3).smul contDiffAt_const)
    have Wc : ContDiffAt ℝ ∞ W x := by
      have K (i:Ix4) : ContDiffAt ℝ ∞ (fun z=>axisRead i z) x := (axisRead i).contDiff.contDiffAt
      have Xa : ContDiffAt ℝ ∞ (fun z=>axisRead 0 z/c z) x := (K 0).div CC Cx
      have N : ContDiffAt ℝ ∞ (fun z=>∑ i:Fin 2,∑ j:Fin 2,g i j z*d i z*d j z) x := by
        apply ContDiffAt.sum
        intro i _
        apply ContDiffAt.sum
        intro j _
        exact ((GG i j).mul (DD i)).mul (DD j)
      have XC4 : ContDiffAt ℝ ∞ (fun z=>4*c z) x := contDiffAt_const.mul CC
      have J4 : 4*c x≠0 := mul_ne_zero (by norm_num) Cx
      have P0 := ((((Xa.pow 2).neg.div XC4 J4).mul N).smul (contDiffAt_const (c:=eAxis (0:Ix4))))
      have P1 := CC.smul (contDiffAt_const (c:=eAxis (1:Ix4)))
      have X2 : ContDiffAt ℝ ∞ (fun z=>axisRead 0 z/c z/2) x := Xa.div contDiffAt_const (by norm_num)
      have P2 := ((X2.mul (DD 0)).smul (contDiffAt_const (c:=eAxis (2:Ix4))))
      have P3 := ((X2.mul (DD 1)).smul (contDiffAt_const (c:=eAxis (3:Ix4))))
      exact (K 1).smul (((P0.add P1).add P2).add P3)
    exact ((A.actual_exp_contDiffAt_infty hA Jx).comp x (Fc.prodMk Wc)).contDiffWithinAt
  have dφ := Hd.fderiv
  have pos0 : 0<axisRead 0 (fderiv ℝ Φ p (eAxis 0)) := by
    rw [dφ]
    simpa [gncActualFourQuadrantBoostCL,axisRead,eAxis] using inv_pos.mpr C0
  have pos1 : 0<axisRead 1 (fderiv ℝ Φ p (eAxis 1)) := by
    rw [dφ]
    simpa [gncActualFourQuadrantBoostCL,axisRead,eAxis] using C0
  have S0 := gnc_actual_axis_sign_germ_from_true_axis_eq Φ _ Metric.isOpen_ball p pB PH 0 A0
      (axis.mono (fun x H hx=>(H.1 hx).2)) pos0
  have S1 := gnc_actual_axis_sign_germ_from_true_axis_eq Φ _ Metric.isOpen_ball p pB PH 1 B0
      (axis.mono (fun x H hx=>(H.2 hx).2)) pos1
  filter_upwards [S0,S1] with x L R
  exact ⟨and_congr L.2.1 R.2.1,and_congr L.2.2 R.2.2⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_true_Exp_transition_smooth_inverse_and_normal_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_Exp_transition_true_open_and_closed_quadrants
