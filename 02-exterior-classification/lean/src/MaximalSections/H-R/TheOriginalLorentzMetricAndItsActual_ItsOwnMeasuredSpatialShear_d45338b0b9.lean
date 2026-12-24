import C30RTod5OneGenuinelyBoundedPositiveSpatialGramAndItsOwnDeterminantMarginPayTheUniformInverseEllipticityOfEveryMeasuredPhysicalChordR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "R3m" => Matrix Ix3 Ix3 ℝ

/-- The coefficient in the true tilt-slope operator is the inverse of
the *own* measured induced spatial Gram, multiplied by its actual
positive volume divided by its original pressure. The determinant
margin is computed from the same physical four-tensor, not assumed
as an independent ellipticity condition on the graph chords. -/
theorem c30rTod5_the_genuine_tilted_normal_flux_owns_one_uniform_elliptic_symbol_from_its_same_four_metric_pressure_and_spatial_slot_price
    (B d m M:ℝ)(dp:0<d)(mp:0<m)(Mp:0<M):
    ∃ell>0,∀(G:Cov2)(x:V)(t:ℝ)(p:V),
      let z:=actualGraphNativeFullJetEvent (x,t,p)
      let A:=G z
      let K:=actualFillingGraphShearedMetric A (fun i=>p i)
      let h:=actualFillingAdaptedSpatialMetric K
      let P:=actualGraphNativeFullJetPressure G (x,t,p);
      A.det≤ -d→A.transpose=A→m≤P→P≤M→‖h‖≤B→
      (∀i:Ix3,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,t,p))→
      (∃L:E≃L[ℝ]E,∀u v,actualFillingPair4 A u v=graphMinkowskiPair (L u) (L v))→
      ∀v:V,ell*‖v‖^2≤∑i:Ix3,
        (∑j:Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,t,p) (0,0,endUnitAxis j)*v j)*v i:=by
  have md:0<m*d:=mul_pos mp dp
  obtain ⟨l,lp,paid⟩:=c30rTod5_one_uniform_true_spatial_gram_bound_and_its_actual_positive_determinant_margin_pay_the_inverse_symbol_at_every_original_tilt B (m*d) md
  let a:=Real.sqrt (m*d)/M
  have ap:0<a:=div_pos (Real.sqrt_pos.mpr md) Mp
  refine ⟨a*l,mul_pos ap lp,?_⟩
  intro G x t p z A K h P neg sym low up hb f frame v
  have nd:A.det<0:=neg.trans_lt (neg_lt_zero.mpr dp)
  have uA:IsUnit A.det:=isUnit_iff_ne_zero.mpr nd.ne
  have pP:0<P:=mp.trans_le low
  have symI:(A⁻¹).transpose=A⁻¹:=by rw [Matrix.transpose_nonsing_inv,sym]
  have dK:K.det=A.det:=(actualFilling_graph_shear_pressure_no_rescale A (fun i=>p i) uA).1
  have uK:IsUnit K.det:=dK.symm ▸ uA
  have pK:-(K⁻¹ 0 0)=P:=by
    rw [(actualFilling_actual_graph_shear_inverse_physical_slots A (fun i=>p i) uA symI).1]
    change -(A⁻¹ 0 0-2*(∑ i:Ix3,A⁻¹ 0 i.succ*p i)+
      (∑ i:Ix3,∑ j:Ix3,A⁻¹ i.succ j.succ*p i*p j))=
      0-A⁻¹ 0 0+2*(∑ i:Ix3,A⁻¹ 0 i.succ*p i)-
      (∑ i:Ix3,∑ j:Ix3,A⁻¹ i.succ j.succ*p i*p j)
    ring
  have hd:h.det=P*(-A.det):=by
    rw [show h.det=K⁻¹ 0 0*K.det from actualFilling_adapted_spatial_det_same_pressure K uK,dK]
    linarith only [congrArg (fun y:ℝ=>y*A.det) pK]
  have hl:m*d≤h.det:=by
    rw [hd]
    exact mul_le_mul low (by linarith only [neg]) dp.le pP.le
  have hpos:0<h.det:=md.trans_le hl
  obtain ⟨L,LR⟩:=frame
  obtain ⟨Ji,J₀,Jread⟩:=
    actualFilling_adapted_height_frame_from_same_original_Lorentz A (fun i=>p i)
      (L:E→E) L.injective (map_zero L) LR
  have hp:∀v:V,v≠0→0<(∑i:Ix3,∑j:Ix3,h i j*v j*v i):=
    actualFilling_adapted_spatial_positive_from_same_Lorentz_conormal K uK
      (pK.symm ▸ pP) _ Ji J₀ Jread
  let C₀:=actualFillingHeightShear (fun i=>p i)
  have KS:K.transpose=K:=by
    change (1 • (C₀.transpose*A*C₀)).transpose=1 • (C₀.transpose*A*C₀)
    rw [one_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
  have HS:h.transpose=h:=by
    ext i j
    exact congrArg (fun B:M4=>B i.succ j.succ) KS
  have HH:h.IsHermitian:=by
    ext i j
    simpa only [Matrix.conjTranspose_apply,star_trivial,Matrix.transpose_apply] using
      (congrArg (fun A:R3m=>A i j) HS)
  have hP:h.PosSemidef:=Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨HH,fun w=>by
    by_cases wz:w=0
    · simp [wz]
    · let v':V:=WithLp.toLp 2 w
      have vv:v'≠0:=fun e=>wz (congrArg WithLp.ofLp e)
      have eq:star w ⬝ᵥ h *ᵥ w=(∑i:Ix3,∑j:Ix3,h i j*v' j*v' i):=by
        simp only [dotProduct,mulVec,Finset.mul_sum,Pi.star_apply,star_trivial]
        exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
          change w i*(h i j*w j)=h i j*w j*w i
          ring))
      rw [eq]
      exact (hp v' vv).le⟩
  let b:=Real.sqrt h.det*P⁻¹
  have b₀:0≤b:=mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr pP.le)
  have ab:a≤b:=by
    have t:M⁻¹≤P⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le pP up
    have h:=mul_le_mul (Real.sqrt_le_sqrt hl) t (inv_nonneg.mpr Mp.le) (Real.sqrt_nonneg h.det)
    simpa only [a,b,div_eq_mul_inv] using h
  have rows(i j:Ix3):fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ)
      (x,t,p) (0,0,endUnitAxis j)=b*(h⁻¹) i j:=
    actualGraph_same_tilted_frozen_flux_gradient_symbol G x t p i j (f i) nd symI pP hpos
  have eq:(∑i:Ix3,
      (∑j:Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,t,p) (0,0,endUnitAxis j)*v j)*v i)
      =b*(∑i:Ix3,∑j:Ix3,(h⁻¹) i j*v j*v i):=by
    simp only [rows,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [eq]
  have l0:0≤l*‖v‖^2:=mul_nonneg lp.le (sq_nonneg _)
  calc
    a*l*‖v‖^2=a*(l*‖v‖^2):=by ring
    _≤b*(l*‖v‖^2):=mul_le_mul_of_nonneg_right ab l0
    _≤b*(∑i:Ix3,∑j:Ix3,(h⁻¹) i j*v j*v i):=
      mul_le_mul_of_nonneg_left (paid h hb hl hP v) b₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_tilted_normal_flux_owns_one_uniform_elliptic_symbol_from_its_same_four_metric_pressure_and_spatial_slot_price
