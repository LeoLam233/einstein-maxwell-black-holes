import C30RTod5TheActualMixedEndNormalBlockHasItsLiteralRindlerValueAtEveryAngleOfEachOriginalReceivingRoom
import C30RTod5TheExactTransverseMixedRindlerModelOfAnActualPositiveScreenHasItsPhysicalNegativeDeterminantAndAbsoluteInverseClock

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix Metric
open C30RSeatEnds Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The actual travel columns in the two-normal room. They are obtained by
the same clock/radius differential, not a different orthonormal frame. -/
def c30rTod5MixedNativeTravelLeg (κ:ℝ) : Ix4→E :=
 ![κ • eAxis 0 - κ • eAxis 1, eAxis 0 + eAxis 1, eAxis 2, eAxis 3]

def c30rTod5MixedNativeTravelGram (κ:ℝ)(g:Cov2)(p:E):C30RTod5AnnulusTensor :=
 fun i j=>chartB g p (c30rTod5MixedNativeTravelLeg κ i) (c30rTod5MixedNativeTravelLeg κ j)

private theorem actualReadFixedLeg_cont (g:Cov2)(O:Set E)
    (smooth:∀i j,ContinuousOn (fun z=>g z i j) O)(u v:E):
    ContinuousOn (fun p=>chartB g p u v) O:=by
  have eq:(fun p=>chartB g p u v)=(fun p:E=>∑i:Ix4,v i*(∑j:Ix4,u j*g p j i)):=by
    funext p
    conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,mul_assoc]
  rw [eq]
  exact continuousOn_finsetSum _ (fun i _=>continuousOn_const.mul (continuousOn_finsetSum _ (fun j _=>continuousOn_const.mul (smooth j i))))

private theorem nativeTravel_zero (g:Cov2)(κ:ℝ)(p:E)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)
    (normal:∀u v:E,chartB g p u v=(u 0*v 1+u 1*v 0)/2+γ (u 2,u 3) (v 2,v 3)):
    c30rTod5MixedNativeTravelGram κ g p=c30rTod5NormalizedMixedRindlerFourMatrix κ γ:=by
  have a:γ ((0:ℝ),0)=0:=map_zero γ
  ext i j
  rw [c30rTod5MixedNativeTravelGram,normal]
  fin_cases i <;> fin_cases j <;>
    simp [c30rTod5MixedNativeTravelLeg,c30rTod5NormalizedMixedRindlerFourMatrix,
      eAxis,a,show (((0:ℝ),0):Ω)=0 by rfl] <;> ring

/-- On an arbitrary true compact subroom of the same mixed atlas the entire
physical normalized Gram, not just one clock slot, uniformly approaches
the exact angular metric with literal radial unit and the true κ. The same
bound holds for the original metric in every actual stationary translate.
The zero-axis value is that of the written extension, never a point of M. -/
theorem c30rTod5_the_same_mixed_end_supplies_the_uniform_full_gram_price_for_its_native_rindler_cap_on_every_compact_subroom
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
    (G:Ω×C→M)(κ:ℝ)(kp:0<κ)
    (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(i:C)
    (K:Set C)(kc:IsCompact K)(KN:K⊆(A i).near)
    (dθ:∀ y∈K,DifferentiableAt ℝ ((A y).θ ∘ (A i).θ.symm:Ω→Ω) ((A i).θ y))
    (pos:∀ y∈K,∀u:Ω,u≠0→0<c30rTod5GenuineMixedLimitingAngularGram (A i).g ((A i).θ y) u u):
    let L:= c30rTod5GenuineMixedAngularInjection
    let V:=eAxis 0 + eAxis 1
    let P(y:C):= c30rTod5NormalizedMixedRindlerFourMatrix κ
      (c30rTod5GenuineMixedLimitingAngularGram (A i).g ((A i).θ y))
    ContinuousOn P K ∧ (∀y∈K,(P y).det<0∧((P y)⁻¹) 0 0<0) ∧
    ∀ ε>0,∃d>0,d≤(A i).ζ ∧ ∀y∈K,∀r∈Ioo (0:ℝ) d,∀s:ℝ,
      let p:=L ((A i).θ y)+r • V
      let X:=(A i).X
      p∈(A i).O ∧ X p=G ((r,r),y) ∧
      dist (c30rTod5MixedNativeTravelGram κ
        (restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g) p) (P y)<ε:=by
  intro L V P
  let A₀:=A i
  let P₀(y:C):E:=L (A₀.θ y)
  let TM(z:E):C30RTod5AnnulusTensor:=c30rTod5MixedNativeTravelGram κ A₀.g z
  have inside0(y:C)(hy:y∈K):P₀ y∈A₀.U:=A₀.foot y (KN hy)
  have tm:ContinuousOn TM A₀.O:=by
    apply continuousOn_pi.mpr;intro j
    apply continuousOn_pi.mpr;intro k
    exact actualReadFixedLeg_cont A₀.g A₀.O (fun a b=>(A₀.smooth a b).1.continuousOn) _ _
  have γlaw(y:C)(hy:y∈K): TM (P₀ y)=P y:=
    nativeTravel_zero A₀.g κ _ _
      (c30rTod5_the_same_mixed_room_has_the_original_rindler_normal_block_and_its_own_screen_at_every_actual_overlap_label
        H G κ i y A₀ (A y) (KN hy) (dθ y hy))
  have p₀:ContinuousOn P₀ K:=
    L.continuous.continuousOn.comp (A₀.θ.continuousOn.mono (fun _ hy=>A₀.use (KN hy))) (fun _ _=>mem_univ _)
  have limCont:ContinuousOn P K:=(tm.comp p₀ (fun y hy=>A₀.in_chart (inside0 y hy))).congr (fun y hy=>(γlaw y hy).symm)
  have Gsym:= (c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A₀).2.1
  refine ⟨limCont,?_,?_⟩
  · intro y hy
    obtain ⟨_,D,T⟩:=c30rTod5_the_native_rindler_coframe_limit_has_negative_determinant_and_its_literal_inverse_clock
      κ kp _ (Gsym y (KN hy)) (pos y hy)
    exact ⟨D,T.trans_lt (neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos kp)))⟩
  · intro ε ep
    let B:=(fun z:E×ℝ=>z.1+z.2 • V) '' (A₀.U ×ˢ Icc (0:ℝ) A₀.ζ)
    have bc:IsCompact B:=(A₀.compact_foot.prod isCompact_Icc).image
      (continuous_fst.add (continuous_snd.smul continuous_const))
    have bi:B⊆A₀.O:=by
      rintro z ⟨⟨y,r⟩,⟨hy,hr⟩,rfl⟩
      exact A₀.inside y hy r hr
    obtain ⟨a,ap,unif⟩:=Metric.uniformContinuousOn_iff.mp
      (bc.uniformContinuousOn_of_continuous (tm.mono bi)) ε ep
    let b:=‖V‖+1
    have bp:0<b:=add_pos_of_nonneg_of_pos (norm_nonneg V) zero_lt_one
    let d:=min A₀.ζ (a/b)
    have dl:d≤A₀.ζ:=min_le_left _ _
    refine ⟨d,lt_min A₀.positive (div_pos ap bp),dl,?_⟩
    intro y hy r hr s p X
    have rI:r∈Icc (0:ℝ) A₀.ζ:=⟨hr.1.le,hr.2.le.trans dl⟩
    have pl:p∈B:=⟨(P₀ y,r),⟨inside0 y hy,rI⟩,rfl⟩
    have ql:P₀ y∈B:=⟨(P₀ y,0),⟨inside0 y hy,⟨le_rfl,A₀.positive.le⟩⟩,by simp⟩
    have diff:dist p (P₀ y)<a:=by
      have ht:r*b<a:=(lt_div_iff₀ bp).mp (hr.2.trans_le (min_le_right _ _))
      change dist (P₀ y+r • V) (P₀ y)<a
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.1.le).trans_lt ht
    have ax:p 0=r ∧ p 1=r ∧ (p 2,p 3)=A₀.θ y:=by
      dsimp only [p,P₀,L,V]
      simp [c30rTod5GenuineMixedAngularInjection,eAxis] <;> rfl
    obtain ⟨_,_,eq,sourceG,_⟩:=A₀.positive_room p (bi pl) (ax.1.symm ▸ hr.1) (ax.2.1.symm ▸ hr.1)
    rw [ax.1,ax.2.1,ax.2.2,A₀.θ.left_inv (A₀.use (KN hy))] at eq
    refine ⟨bi pl,eq,?_⟩
    have same:=a_stationary_translate_of_every_original_material_room_reads_the_same_two_physical_fields_in_its_unchanged_coordinate_columns H X s
    have q:(restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g) p=A₀.g p:=
      (congrFun same.1 p).trans sourceG.symm
    have eql:c30rTod5MixedNativeTravelGram κ
        (restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X) H.g) p=TM p:=by
      ext j k
      exact congrArg (fun g:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>g) p
        (c30rTod5MixedNativeTravelLeg κ j) (c30rTod5MixedNativeTravelLeg κ k)) q
    rw [eql,←γlaw y hy]
    exact unif p pl (P₀ y) ql diff
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_mixed_end_supplies_the_uniform_full_gram_price_for_its_native_rindler_cap_on_every_compact_subroom
