import C30RTod5TheActualFixedAlphaExtremeCoordinatePullRetainsItsOwnFourLorentzSlotsAndTheSameInverseClock
import Mathlib.Topology.Instances.Matrix
import C30RTod5TheRadiallyCorrectedOriginalClockAndItsSameFixedRetainedPhysicalTensorPayTheEntireWeightedJetReserveBeforeAnyGraphR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)

private theorem c30rTod5_bounded_true_four_matrices_with_det_margin_have_one_inverse_slot_bound
    (B ν:ℝ)(νp:0<ν):∃C≥0,∀M:Matrix Ix4 Ix4 ℝ,
      graphMatrixPrice M B→M.det≤ -ν→graphMatrixPrice M⁻¹ C:=by
  let P:Set (Matrix Ix4 Ix4 ℝ):=univ.pi (fun _=>univ.pi (fun _=>Icc (-B) B))
  have K:IsCompact P:=isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))
  have f(i j:Ix4):Continuous (fun M:Matrix Ix4 Ix4 ℝ=>M.adjugate i j):=by
    have first:Continuous (fun M:Matrix Ix4 Ix4 ℝ=>M i):=continuous_apply i
    have last:Continuous (fun R:Ix4→ℝ=>R j):=continuous_apply j
    exact (last.comp first).comp
      (continuous_id : Continuous (fun M:Matrix Ix4 Ix4 ℝ=>M)).matrix_adjugate
  have b(i j:Ix4):∃C≥0,∀M∈P,|M.adjugate i j|≤C:=by
    obtain ⟨b,h⟩:=K.bddAbove_image ((f i j).abs.continuousOn)
    exact ⟨max 0 b,le_max_left _ _,fun M hm=>(h (mem_image_of_mem _ hm)).trans (le_max_right _ _)⟩
  choose C C0 d using b
  let R:=∑i:Ix4,∑j:Ix4,C i j
  have R0:0≤R:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>C0 i j))
  refine ⟨ν⁻¹*R,mul_nonneg (inv_nonneg.mpr νp.le) R0,?_⟩
  intro M mb md i j
  have u:IsUnit M.det:=isUnit_iff_ne_zero.mpr (ne_of_lt (md.trans_lt (neg_lt_zero.mpr νp)))
  have hM:M∈P:=by
    refine mem_pi.mpr (fun k _=>mem_pi.mpr (fun l _=>?_))
    exact abs_le.mp (mb k l)
  have v:ν≤|M.det|:=by
    rw [abs_of_neg (md.trans_lt (neg_lt_zero.mpr νp))]
    linarith only [md]
  have t:|M.adjugate i j|≤R:=(d i j M hM).trans
    ((Finset.single_le_sum (fun j _=>C0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>C0 k l)) (Finset.mem_univ i)))
  change |(M⁻¹ : Matrix Ix4 Ix4 ℝ) i j|≤ν⁻¹*R
  have inv : (M⁻¹ : Matrix Ix4 Ix4 ℝ) i j=(↑u.unit⁻¹:ℝ)*M.adjugate i j:=
    congrArg (fun N:Matrix Ix4 Ix4 ℝ=>N i j) (Matrix.nonsing_inv_apply M u)
  rw [inv]
  rw [Units.val_inv_eq_inv_val,IsUnit.unit_spec,abs_mul,abs_inv]
  have vi : |M.det|⁻¹ ≤ ν⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le νp v
  exact mul_le_mul vi t (abs_nonneg _) (inv_nonneg.mpr νp.le)

variable {M Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace Y][ChartedSpace A Y][IsManifold I₂ ∞ Y]

/-- The actual scaled Gaussian determinant margin transfers to the
same original fixed-alpha writing, using its genuinely invertible
smooth Jacobian on a fixed compact buffer. All inverse slots of the
original spacetime pull are then paid uniformly, rather than
presumed from just the inverse time slot. -/
theorem c30rTod5_the_actual_original_extreme_determinant_margin_and_two_jet_prices_give_all_inverse_slots_after_its_true_fixed_alpha_change
    (g:MetricField M)(X:ℝ→E→M)(a:OpenPartialHomeomorph Y A)(Φ:Y×ℝ→Y)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (K:Set E)(Kc:IsCompact K)(B η ν:ℝ)(ηp:0<η)(νp:0<ν):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε∘Ψ) g
    K⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k →
    (∀ε∈Ioo (0:ℝ) η,∀z∈K,(restMassActualNativeSpacetimeTensorPull (X ε) g (Ψ z)).det≤ -ν)→
    (∀ε∈Ioo (0:ℝ) η,∀z∈K,graphMatrixPrice (G ε z) B)→
    ∃δ>0,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,(G ε z).det≤ -δ ∧ graphMatrixPrice (G ε z)⁻¹ C:=by
  intro Ψ G hu d Bp
  let U:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k
  let Jac:E→Matrix Ix4 Ix4 ℝ:=fun z i j=>fderiv ℝ Ψ z (eAxis j) i
  obtain ⟨Uo,_,fs,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ k Fs as bs zero add
  have fS:ContDiffOn ℝ ∞ Ψ U:=fs
  have Dc:ContDiffOn ℝ ∞ (fderiv ℝ Ψ) U:=fS.fderiv_of_isOpen Uo (by simp)
  have ac:ContinuousOn Jac U:=by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (axisRead i).continuous.comp_continuousOn ((Dc.clm_apply contDiffOn_const).continuousOn)
  have c:ContinuousOn (fun z=>|(Jac z).det|) K:=
    ((continuous_id : Continuous (fun M:Matrix Ix4 Ix4 ℝ=>M)).matrix_det.abs.comp_continuousOn ac).mono hu
  have det(ε:ℝ)(he:ε∈Ioo (0:ℝ) η)(z:E)(hz:z∈K):
      IsUnit (Jac z).det ∧
      G ε z=(Jac z).transpose*restMassActualNativeSpacetimeTensorPull (X ε) g (Ψ z)*(Jac z):=by
    have u:IsUnit (restMassActualNativeSpacetimeTensorPull (X ε) g (Ψ z)).det:=
      isUnit_iff_ne_zero.mpr (ne_of_lt ((d ε he z hz).trans_lt (neg_lt_zero.mpr νp)))
    have s:=c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      g (X ε) a Φ k Fs as bs zero add z (hu hz) u
    exact ⟨s.1,s.2.2.1⟩
  have hp:∃m>0,∀z∈K,m≤|(Jac z).det|:=by
    by_cases h:K.Nonempty
    · obtain ⟨x,hx,hmin⟩:=Kc.exists_isMinOn h c
      have inside:η/2∈Ioo (0:ℝ) η:=⟨half_pos ηp,half_lt_self ηp⟩
      have nn:0 < |(Jac x).det| :=abs_pos.mpr (isUnit_iff_ne_zero.mp (det _ inside x hx).1)
      exact ⟨_,nn,fun z hz=>hmin hz⟩
    · exact ⟨1,one_pos,fun z hz=>(h ⟨z,hz⟩).elim⟩
  obtain ⟨m,mp,s⟩:=hp
  let δ:=ν*m^2
  have δp:0<δ:=mul_pos νp (sq_pos_of_pos mp)
  obtain ⟨C,C0,cc⟩:=c30rTod5_bounded_true_four_matrices_with_det_margin_have_one_inverse_slot_bound B δ δp
  refine ⟨δ,δp,C,C0,?_⟩
  intro ε he z hz
  obtain ⟨_,eq⟩:=det ε he z hz
  have q:(G ε z).det=
      (Jac z).det^2*(restMassActualNativeSpacetimeTensorPull (X ε) g (Ψ z)).det:=by
    rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have sq:m^2≤(Jac z).det^2:=by
    rw [←sq_abs ((Jac z).det)]
    exact pow_le_pow_left₀ mp.le (s z hz) _
  have D:(G ε z).det≤ -δ:=by
    rw [q]
    calc
      _≤(Jac z).det^2*(-ν):=mul_le_mul_of_nonneg_left (d ε he z hz) (sq_nonneg _)
      _≤m^2*(-ν):=mul_le_mul_of_nonpos_right sq (neg_nonpos.mpr νp.le)
      _= -δ:=by dsimp only [δ];ring
  exact ⟨D,cc _ (Bp ε he z hz) D⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_extreme_determinant_margin_and_two_jet_prices_give_all_inverse_slots_after_its_true_fixed_alpha_change
