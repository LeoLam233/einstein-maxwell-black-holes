import TOD6_HORIZON_GENERATOR_ACTUAL_REAL_NORMAL_RADIAL_ARC_R2

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- The moving center/direction only have to be continuous on their
parameter space. Their radial derivative is continuous as well because
the chart solution is C² jointly in the position/velocity initial phase. -/
theorem other_end_actual_moving_geodesic_chart_phases_have_the_true_continuous_radial_jet
    {P : Type*} [TopologicalSpace P] {G : Cov2} {O : Set SpaceTimeModel}
    (a v : P→SpaceTimeModel) (x:P) (A : ActualChartIVP G O (a x)) (hG : RegularSpray G O)
    (ha : ContinuousAt a x) (hv : ContinuousAt v x) :
    let m : ℝ×P→GeodesicState := fun q => (a q.2,q.1 • v q.2)
    let Y := fun q => A.exp (m q)
    let W := fun q => (fderiv ℝ A.exp (m q)) (0,v q.2)
    ContinuousAt Y (0,x) ∧ ContinuousAt W (0,x) ∧ W (0,x) = v x ∧
      (∀ᶠ y in 𝓝 x, Y (0,y) = a y) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),x), m q∈A.domain ∧ HasDerivAt (fun s => Y (s,q.2)) (W q) q.1) := by
  let m : ℝ×P→GeodesicState := fun q => (a q.2,q.1 • v q.2)
  let Y := fun q => A.exp (m q)
  let W := fun q => (fderiv ℝ A.exp (m q)) (0,v q.2)
  have hV : ContinuousAt (fun q : ℝ×P => v q.2) (0,x) := hv.comp continuous_snd.continuousAt
  have hM : ContinuousAt m (0,x) :=
    (ha.comp continuous_snd.continuousAt).prodMk (continuous_fst.continuousAt.smul hV)
  have h0 : m (0,x)=(a x,0) := by simp only [m,zero_smul]
  have hd : m (0,x)∈A.domain := h0.symm ▸ A.domain_mem
  have hReg : ContDiffAt ℝ (1+1) A.exp (m (0,x)) := (A.joint_regular hd).snd
  have hD : ContinuousAt (fderiv ℝ A.exp) (m (0,x)) := hReg.fderiv_right_succ.continuousAt
  have hNear : ∀ᶠ q in 𝓝 ((0:ℝ),x), m q∈A.domain := hM.preimage_mem_nhds (A.domain_open.mem_nhds hd)
  refine ⟨hReg.continuousAt.comp hM,(hD.comp hM).clm_apply (continuousAt_const.prodMk hV),?_,?_,?_⟩
  · change fderiv ℝ A.exp (m (0,x)) (0,v x)=v x
    rw [h0]
    have hF : fderiv ℝ A.exp (a x,0) = (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).comp
        (ActualChartIVP.shear : GeodesicState→L[ℝ]GeodesicState) := A.joint_deriv_rest.snd.fderiv
    rw [hF]
    change 0 + v x = v x
    exact zero_add _
  · have hDom : ∀ᶠ y in 𝓝 x, (a y,0)∈A.domain :=
      (ha.prodMk continuousAt_const).preimage_mem_nhds (A.domain_open.mem_nhds A.domain_mem)
    filter_upwards [hDom] with y hy
    simpa only [Y,m,zero_smul] using A.exp_zero hG hy
  · filter_upwards [hNear] with q hq
    refine ⟨hq,?_⟩
    have hE : HasFDerivAt A.exp (fderiv ℝ A.exp (m q)) (m q) :=
      (((A.joint_regular hq).snd : ContDiffAt ℝ (1+1) A.exp (m q)).differentiableAt (by decide)).hasFDerivAt
    have hV' : HasDerivAt (fun s : ℝ => s • v q.2) (v q.2) q.1 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id q.1).smul_const (v q.2)
    have hInner : HasDerivAt (fun s : ℝ => (a q.2,s • v q.2)) (0,v q.2) q.1 :=
      (hasDerivAt_const q.1 (a q.2)).prodMk hV'
    have hChain := hE.comp_hasDerivAt q.1 hInner
    exact hChain

end
end EMClassification
#print axioms EMClassification.other_end_actual_moving_geodesic_chart_phases_have_the_true_continuous_radial_jet
