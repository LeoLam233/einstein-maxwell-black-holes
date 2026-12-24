import C30RSeatHorizontalNativeSmoothData
import C30RSeatHorizontalLorentz

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_native_rank_has_its_true_inverse_on_the_open_original_denominator_room (s:ℝ)
    (x:M) (positive : 0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x)) (v:TVec x) :
    c30rNativeRankUndo H s x (c30rNativeFiberRank H s x v)=v ∧
      c30rNativeFiberRank H s x (c30rNativeRankUndo H s x v)=v := by
  let T:=H.T x
  let ξ:=H.g x T
  let l:=c30rSourceLambda s
  let q:=sharpQ l (c30rOriginalF H x)
  have q0:q≠0:=positive.ne'
  have form:q=1+l*ξ T:= by change 1-l*(-H.g x T T)=_;ring
  have c (u:TVec x) : c30rNativeFiberRank H s x u=u-(l/q*ξ u) • T:=c30rNativeRankRead s x u
  have b (u:TVec x) : c30rNativeRankUndo H s x u=u+(l*ξ u) • T := by
    change u+(l • (ξ u • T))=_ ;rw [smul_smul]
  constructor
  · rw [b,c,map_sub,map_smul,smul_eq_mul]
    have E : l*(ξ v-l/q*ξ v*ξ T)=l/q*ξ v := by field_simp [q0];rw [form];ring
    rw [E,sub_add_cancel]
  · rw [c,b,map_add,map_smul,smul_eq_mul]
    have E : l/q*(ξ v+l*ξ v*ξ T)=l*ξ v := by field_simp [q0];rw [form];ring
    rw [E,add_sub_cancel_right]

theorem c30rTod5_native_rank_is_the_actual_physical_congruence_on_the_open_original_denominator_room
    (Q : ActualNormalizedErnstPotentials H) (s:ℝ)
    (x:M) (positive : 0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x)) (v w:TVec x) :
    c30rGlobalSharpTensor Q s x v w=c30rSharpFactor Q s x * H.g x (c30rNativeFiberRank H s x v) (c30rNativeFiberRank H s x w) := by
  let T:=H.T x
  let f:=c30rOriginalF H x
  let l:=c30rSourceLambda s
  let q:=sharpQ l f
  have q0:q≠0:=positive.ne'
  have pair : H.g x v T=H.g x T v := actualMetric_symmetry H.g H.lorentz x v T
  have tt : H.g x T T= -f:= by simp [f,c30rOriginalF,T]
  rw [c30rGlobalSharpEval,c30rNativeRankRead,c30rNativeRankRead]
  congr 1
  change H.g x v w-(sharpC l f/q^2)*(H.g x T v*H.g x T w)=H.g x (v-(l/q*H.g x T v) • T) (w-(l/q*H.g x T w) • T)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,pair,tt]
  have ff : l*(2-l*f)=2*l*q+l^2*f := by dsimp [q,sharpQ];ring
  unfold sharpC
  rw [ff]
  field_simp [q0]
  ring

/-- Native real parameter, original orbit chamber and physical
Ernst/rank denominators. It is a true open region of the same
unchanged original product. In particular it does not turn a
closed continuation interval into a supposed open hypothesis. -/
def c30rTod5ActualOpenRawSharpRoom
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) : Set (ℝ×SpaceTimeModel) :=
  {z|c30rInsideSource H p z.2 ∧ 1+z.1≠0 ∧
    0<c30rDataDen (z.1,c30rOldData D Q p z.2) ∧
    0<c30rDataRealD (z.1,c30rOldData D Q p z.2)}

set_option maxHeartbeats 0 in
theorem c30rTod5_raw_sharp_room_is_genuinely_open_and_jointly_smooth_in_the_same_parameter_and_all_original_columns
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) :
    let U := c30rTod5ActualOpenRawSharpRoom D Q p
    IsOpen U ∧
    (∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>c30rGSharpFromOriginal D Q p z.1 z.2 a b) U) ∧
    ∀ z∈U,∃ F : TVec (c30rSourceRoom D p z.2)≃L[ℝ]SpaceTimeModel,
      ∀ u v,c30rGlobalSharpTensor Q z.1 (c30rSourceRoom D p z.2) u v=graphMinkowskiPair (F u) (F v) := by
  intro U
  let e : ℝ×SpaceTimeModel→ℝ×C30ROldData := fun z=>(z.1,c30rOldData D Q p z.2)
  have o := c30rInsideSourceOpen H p
  have old (z : ℝ×SpaceTimeModel) (Z : z∈U) : ContDiffAt ℝ ∞ e z :=
    contDiffAt_fst.prodMk ((c30rGenuineOriginalSourceDataSmooth D Q p z.2 Z.1).comp z contDiffAt_snd)
  have alg (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      ContDiffAt ℝ ∞ (c30rDataDen∘e) z ∧ ContDiffAt ℝ ∞ (c30rDataRealD∘e) z := by
    have A : ContDiffAt ℝ ∞ c30rDataDen (e z) := by
      have Nz : 1+(e z).1≠0 := Z.2.1
      unfold c30rDataDen c30rSourceLambda
      fun_prop (disch:=assumption)
    have B : ContDiffAt ℝ ∞ c30rDataRealD (e z) := by unfold c30rDataRealD; fun_prop
    exact ⟨A.comp z (old z Z),B.comp z (old z Z)⟩
  refine ⟨?_,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z Z
    have A : ∀ᶠ q in 𝓝 z,c30rInsideSource H p q.2 :=
      continuous_snd.continuousAt.tendsto.eventually (o.mem_nhds Z.1)
    have B : ∀ᶠ q in 𝓝 z,1+q.1≠0 :=
      (isOpen_ne_fun
        (show Continuous (fun q : ℝ×SpaceTimeModel=>1+q.1) from continuous_const.add continuous_fst)
        continuous_const).eventually_mem Z.2.1
    have C := (alg z Z).1.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds Z.2.2.1)
    have D := (alg z Z).2.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds Z.2.2.2)
    filter_upwards [A,B,C,D] with q Q R S T
    exact ⟨Q,R,S,T⟩
  · intro a b z Z
    have lp : 0<c30rDataL (e z) := div_pos Z.2.2.2 Z.2.2.1
    have M := c30rFullChartMatrixSmooth (e z) Z.2.1 Z.2.2.1.ne' lp.ne'
    have G := M.comp z (old z Z)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_pi.mp (contDiffAt_pi.mp G a) b).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (o.mem_nhds Z.1)] with y Y
    exact (c30rDataSourceMetricEquation D Q p y.1 y.2 Y a b).symm
  · intro z Z
    let y := c30rSourceRoom D p z.2
    let s := z.1
    let l := c30rSourceLambda s
    let q := sharpQ l (c30rOriginalF H y)
    have clock := c30rSourceClockIsOriginal D p z.2 Z.1
    have opt : c30rDataDen (e z)=q := by
      have gc : c30rSourceMetric D p z.2 0 0=H.g y (H.T y) (H.T y) := by
        change H.g y (mfderiv STModel STModel (c30rSourceRoom D p) z.2 (eAxis 0))
          (mfderiv STModel STModel (c30rSourceRoom D p) z.2 (eAxis 0))=_
        rw [clock]
      change 1+l*c30rSourceMetric D p z.2 0 0=1-l*(-H.g y (H.T y) (H.T y))
      rw [gc]
      ring
    have qp : 0<q := opt ▸ Z.2.2.1
    have dp : 0<actualPhysicalD H Q.a Q.b Q.ψ s y :=
      (c30rDataRealDEqualsOriginal D Q p s z.2 Z.1) ▸ Z.2.2.2
    have lp : 0<c30rGlobalL Q s y := div_pos dp qp
    have Ap : 0<c30rSharpFactor Q s y := mul_pos (Real.rpow_pos_of_pos lp _) dp
    let A := c30rSharpFactor Q s y
    let r := Real.sqrt A
    obtain ⟨E,P⟩ := H.lorentz y
    let J := ContinuousLinearEquiv.equivOfInverse (c30rNativeFiberRank H s y) (c30rNativeRankUndo H s y)
      (fun v=>(c30rTod5_native_rank_has_its_true_inverse_on_the_open_original_denominator_room s y qp v).1)
      (fun v=>(c30rTod5_native_rank_has_its_true_inverse_on_the_open_original_denominator_room s y qp v).2)
    let F := J.trans (E.trans (c30rAmbientDilation r (Real.sqrt_pos.mpr Ap).ne'))
    refine ⟨F,?_⟩
    intro u v
    have t (w : TVec y) (i : Ix4) : F w i=r*E (J w) i := rfl
    rw [c30rTod5_native_rank_is_the_actual_physical_congruence_on_the_open_original_denominator_room Q s y qp,P]
    unfold graphMinkowskiPair
    simp only [t]
    have sq : r*r=A := by simpa [r,pow_two] using Real.sq_sqrt Ap.le
    change A*(-(E (J u) 0*E (J v) 0)+∑ i : Ix3,E (J u) i.succ*E (J v) i.succ)=_
    rw [mul_add,Finset.mul_sum]
    have e' (i : Ix4) : A*(E (J u) i*E (J v) i)=r*E (J u) i*(r*E (J v) i) := by rw [←sq]; ring
    simp only [mul_neg,e']

/-- The actual old parameter itself is in this same open room
independently of any f<1 estimate. After the old maximal section
has furnished f<1, the entire real continuation interval is in
the same original regular room. -/
theorem c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z)
    (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (reg : s=1 ∨ c30rOriginalF H (c30rSourceRoom D p z)<1) :
    (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p := by
  have nz : 1+s≠0 := (show 0<1+s by linarith only [S.1]).ne'
  refine ⟨Z,nz,?_⟩
  rcases reg with old|fn
  · subst s
    constructor <;> norm_num [c30rDataDen,c30rDataRealD,c30rSourceLambda]
  · let g := c30rSourceMetric D p z
    let y := c30rSourceRoom D p z
    have gc : g 0 0=H.g y (H.T y) (H.T y) := by
      change H.g y (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))
        (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))=_
      rw [c30rSourceClockIsOriginal D p z Z]
    have Q₀ := (c30rPhysicalLUniformFloor D Q p z fn).2 s S
    have D₀ := c30rPhysicalDenominator_interval_floor Q s S.1 S.2 y
      (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q y fn)
    constructor
    · change 0<1+c30rSourceLambda s*g 0 0
      rw [gc]
      convert Q₀.1 using 1 <;> ring
    · change 0<c30rDataRealD (s,c30rOldData D Q p z)
      rw [c30rDataRealDEqualsOriginal D Q p s z Z]
      exact (sq_pos_of_pos D₀.1).trans_le D₀.2.2.1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_raw_sharp_room_is_genuinely_open_and_jointly_smooth_in_the_same_parameter_and_all_original_columns
#print axioms EMClassification.Tod4.c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
