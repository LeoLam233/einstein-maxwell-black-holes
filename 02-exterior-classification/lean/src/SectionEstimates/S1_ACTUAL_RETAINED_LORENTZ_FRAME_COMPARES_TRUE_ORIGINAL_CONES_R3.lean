import TOD4_TOD5_S1_ACTUAL_CORNER_SAME_VERTICAL_SHARP_CONE_COMPARISONS_R4
import TOD4_S1_ACTUAL_TRUE_CONORMAL_STRICT_ON_NEARBY_FUTURE_CONES_R3
import TOD6_HORIZON_ACTUAL_CORNER_LORENTZ_SPLIT_PHYSICAL_R3
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1800000 in
/-- A genuine normalized Lorentz frame at the original event gives
both sharp nearby cone comparisons in that retained frame. Future
signs here use the original observer, not a second time orientation. -/
theorem ClassificationInput.actualS1_original_retained_lorentz_frame_compares_same_native_future_cones
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (N : ∀ u v,chartB (coordTensor H.g p) (extChartAt STModel p p) (A u) (A v)=
      -u.1*v.1+inner ℝ u.2 v.2)
    (F : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
      (extChartAt STModel p p) (A (1,0)))
    (ε : ℝ) (ε0 : 0<ε) :
    let G := coordTensor H.g p
    let V := writtenTime H.timeDirection p
    let e := extChartAt STModel p
    ∀ᶠ y in 𝓝 (e p),y∈e.target ∧
      (∀ u,ChartCausal G V y u→0<(A.symm u).1 ∧ ‖(A.symm u).2‖≤(1+ε)*(A.symm u).1) ∧
      (∀ v : SpaceModel,‖v‖=1→ChartTimelike G V y (A (1+ε,v))) := by
  intro G V e
  let z := e p
  let L := fun y=>chartB G y
  let u₀ := A (1,0)
  have Z : z∈e.target := e.map_source (mem_extChartAt_source p)
  have T : IsOpen e.target := isOpen_extChartAt_target p
  have C : ChartCone G e.target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction
      p Subset.rfl
  have LC : ContinuousOn L e.target := (actualChartB_smooth H.g H.g_smooth p).continuousOn
  let K := fluxBoxFrame 1 (by norm_num)
  let J := A.symm.trans K
  have read (u v : SpaceTimeModel) : L z u v= -(J u 0*J v 0)+∑ i : Ix3,J u i.succ*J v i.succ := by
    have h := N (A.symm u) (A.symm v)
    rw [A.apply_symm_apply,A.apply_symm_apply] at h
    exact h.trans (horizon_corner_flux_frame_split_flat_pair (A.symm u) (A.symm v)).symm
  let Q : (SpaceTimeModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ u₀
  let P (y : SpaceTimeModel) : SpaceTimeModel→L[ℝ]ℝ := -(Q.comp (L y))
  have PC : ContinuousOn P e.target := ((continuousOn_const (c:=Q)).clm_comp LC).neg
  have Pread (y u : SpaceTimeModel) : P y u= -L y u u₀ := rfl
  have first (u : SpaceTimeModel) (U : ChartCausal G V z u) : 0<P z u := by
    have U0 : u≠0 := by
      intro E
      have h := U.2
      rw [E,map_zero,zero_apply] at h
      exact (lt_irrefl (0:ℝ)) h
    have le := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive
      (L z) J read (V z) u u₀ (C.time z Z) U.1 U.2 F.1.le F.2
    have ne := C.pair_ne_zero Z U0 U.1 F.1
    rw [Pread]
    exact neg_pos.mpr (lt_of_le_of_ne le ne)
  have orient := actualS1_original_conormal_stays_positive_on_nearby_true_future_directions
    G V e.target T z Z C LC P PC first
  obtain ⟨δ,δ0,comparison⟩ := actualS1_corner_same_vertical_controls_both_sharp_cone_comparisons
    (E:=SpaceModel) ε ε0
  let D := A.toContinuousLinearMap
  let s := ‖D‖^2+1
  have s0 : 0<s := by unfold s; positivity
  have Qcorr : ∀ᶠ y in 𝓝 z,‖L y-L z‖<δ/s := by
    have Q := (LC.continuousAt (T.mem_nhds Z)).tendsto.eventually
      (ball_mem_nhds (L z) (div_pos δ0 s0))
    exact Q.mono (fun y Y=>by
      rw [←dist_eq_norm (L y) (L z)]
      exact Y)
  let B (y : SpaceTimeModel) : (ℝ × SpaceModel)→L[ℝ](ℝ × SpaceModel)→L[ℝ]ℝ :=
    (((ContinuousLinearMap.compL ℝ (ℝ × SpaceModel) SpaceTimeModel ℝ).flip D).comp (L y)).comp D
  have Bval (y : SpaceTimeModel) (u v : ℝ × SpaceModel) : B y u v=L y (A u) (A v) := rfl
  filter_upwards [orient,Qcorr] with y Y Qy
  have BQ (u v : ℝ × SpaceModel) :
      |B y u v-(-u.1*v.1+inner ℝ u.2 v.2)|≤δ*‖u‖*‖v‖ := by
    rw [Bval,←N]
    change ‖(L y-L z) (D u) (D v)‖≤_
    let K := L y-L z
    have Q₁ := ((K (D u)).le_opNorm (D v)).trans
      (mul_le_mul_of_nonneg_right (K.le_opNorm (D u)) (norm_nonneg _))
    have Ds : ‖D‖*‖D‖≤s := by unfold s; nlinarith
    calc
      _≤‖K‖*‖D u‖*‖D v‖ := Q₁
      _≤‖K‖*(‖D‖*‖u‖)*(‖D‖*‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (D.le_opNorm u) (norm_nonneg K)) (D.le_opNorm v)
          (norm_nonneg _) (by positivity)
      _=(‖K‖*(‖D‖*‖D‖))*‖u‖*‖v‖ := by ring
      _≤((δ/s)*s)*‖u‖*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul Qy.le Ds (by positivity) (by positivity)) (norm_nonneg _)) (norm_nonneg _)
      _=_ := by rw [div_mul_cancel₀ _ s0.ne']
  obtain ⟨outside,inside⟩ := comparison (B y) BQ
  refine ⟨Y.1,fun u U=>?_,fun v Vv=>?_⟩
  · let q := A.symm u
    have bq : B y q q≤0 := by rw [Bval,A.apply_symm_apply]; exact U.1
    have iv : B y q (1,0)<0 := by
      rw [Bval,A.apply_symm_apply]
      exact neg_pos.mp (Y.2 u U)
    exact outside q bq iv
  · let q : ℝ × SpaceModel := (1+ε,v)
    let r := A q
    obtain ⟨s,sf⟩ := inside v Vv
    have R : L y r r<0 := s
    refine ⟨R,?_⟩
    change L y r (V y)<0
    by_contra! no
    have r0 : r≠0 := by
      intro E
      have E' : q=0 := A.injective (by simpa only [map_zero] using E)
      have f := congrArg Prod.fst E'
      change 1+ε=0 at f
      linarith only [ε0,f]
    have hn := C.pair_ne_zero Y.1 r0 R.le (C.time y Y.1)
    have rp : 0<L y r (V y) := lt_of_le_of_ne no (Ne.symm hn)
    have Ca : ChartCausal G V y (-r) := by
      change L y (-r) (-r)≤0 ∧ L y (-r) (V y)<0
      simp only [map_neg,neg_apply,neg_neg]
      exact ⟨R.le,neg_lt_zero.mpr rp⟩
    have bad := Y.2 (-r) Ca
    have Bv : L y r u₀<0 := sf
    rw [Pread,map_neg,neg_apply,neg_neg] at bad
    exact Bv.not_gt bad

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_retained_lorentz_frame_compares_same_native_future_cones

