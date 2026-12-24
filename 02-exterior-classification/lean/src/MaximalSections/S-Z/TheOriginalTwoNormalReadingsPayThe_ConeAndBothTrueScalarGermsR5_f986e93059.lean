import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ACTUAL_BALANCED_CORNER_NORMAL_COORDINATES_HAVE_A_UNIFORM_DUAL_FUTURE_CONE_APERTURE_FOR_THEIR_LOGARITHMIC_TIME_AND_A_CONTROLLED_RADIAL_COVECTOR_IN_THE_SAME_PHYSICAL_COFRAME_R3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem c30rTod5_true_log_two_axis_derivative
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B:E→ℝ) (da db:E→L[ℝ]ℝ) (r κ:ℝ) (rp:0<r)
    (a:A 0=r) (b:B 0=r) (ad:HasFDerivAt A da 0) (bd:HasFDerivAt B db 0) :
    fderiv ℝ (fun ϕ:E=>(Real.log (A ϕ)-Real.log (B ϕ))/(2*κ)) 0
       = (2*κ)⁻¹ • (r⁻¹ • da-r⁻¹ • db) := by
  have hA:HasFDerivAt (fun v=>Real.log (A v)) (r⁻¹ • da) 0 :=by
    simpa only [a] using ad.log (a.trans_ne rp.ne')
  have hB:HasFDerivAt (fun v=>Real.log (B v)) (r⁻¹ • db) 0 :=by
    simpa only [b] using bd.log (b.trans_ne rp.ne')
  have eq:(fun v=>(Real.log (A v)-Real.log (B v))/(2*κ))=
      (fun v=>(2*κ)⁻¹ • (Real.log (A v)-Real.log (B v))):=funext (fun _=>div_eq_inv_mul _ _)
  rw [eq]
  exact ((hA.sub hB).const_smul ((2*κ)⁻¹)).fderiv

/-- The two logarithms in the actual balanced physical coordinate
window are the same two scalar fields on the stationary exterior.
Once their real open inverse room has been entered, the zero-axes
aperture is paid on a whole compact family, and it pays both the
physical smooth germs and the scaled relative price of the true
clock and logarithmic radius. -/
theorem c30rTod5_the_same_true_balanced_two_axis_reader_gives_actual_scalar_regularity_and_uniform_relative_clock_prices
    (H:ClassificationInput (M:=M) (S:=S))
    {X Y:Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (K:Set X) (kc:IsCompact K) (κ:ℝ) (kp:0<κ)
    (F:X→(ℝ×ℝ×Y)→M) (A B t ρ:M→ℝ) :
    let I:=𝓘(ℝ,(ℝ×ℝ×Y))
    let da:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
    let db: (ℝ×ℝ×Y)→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
    let p (x:X):=F x 0
    let J (x:X):(ℝ×ℝ×Y)→L[ℝ]SpaceTimeModel:=mfderiv I STModel (F x) 0
    Continuous (fun z:X×(ℝ×ℝ×Y)=>H.g (p z.1) (J z.1 z.2) (J z.1 z.2)) →
    Continuous (fun z:X×(ℝ×ℝ×Y)=>H.g (p z.1) (J z.1 z.2) (H.timeDirection (p z.1))) →
    (∀x∈K,Injective (J x) ∧
      let k:=J x (1,(0,0))
      let n:=J x (0,(1,0))
      H.g (p x) k k=0 ∧ H.g (p x) n n=0 ∧ 0<H.g (p x) k n ∧
      FutureCausal H.g H.timeDirection (p x) k ∧ FutureCausal H.g H.timeDirection (p x) (-n) ∧
      ∀ y:Y,H.g (p x) (J x (0,(0,y))) k=0 ∧ H.g (p x) (J x (0,(0,y))) n=0) →
    ∃ U:Set X,IsOpen U ∧ K⊆U ∧ ∃ c>0,∃ C>0,∀ x∈U,∀ r>0,
      A (p x)=r→B (p x)=r→
      HasFDerivAt (A∘F x) da 0→HasFDerivAt (B∘F x) db 0→
      ContMDiffAt I STModel ∞ (F x) 0→Bijective (J x)→
      ContMDiffAt STModel RModel ∞ A (p x)→ContMDiffAt STModel RModel ∞ B (p x)→
      (t=ᶠ[𝓝 (p x)](fun q=>(Real.log (A q)-Real.log (B q))/(2*κ)))→
      (ρ=ᶠ[𝓝 (p x)](fun q=>Real.sqrt (A q*B q)))→
      let ell:=fun q:M=> -Real.log (ρ q)
      let T:=fderiv ℝ (t∘F x) 0
      let L:=fderiv ℝ (ell∘F x) 0
      ContMDiffAt STModel RModel ∞ t (p x) ∧ ContMDiffAt STModel RModel ∞ ell (p x) ∧
      T≠0 ∧ Metric.ball T (c*‖T‖)⊆{a:(ℝ×ℝ×Y)→L[ℝ]ℝ|∀v:(ℝ×ℝ×Y),FutureCausal H.g H.timeDirection (p x) (J x v)→0<a v}
      ∧ ‖L‖≤C*‖T‖ := by
  intro I da db p J gct fct axes
  obtain ⟨U,Uo,KU,c,cp,C,Cp,raw⟩:=
    H.the_actual_two_logarithmic_readers_in_a_normal_corner_frame_have_a_uniform_physical_future_covector_aperture_and_a_bounded_logarithmic_radius_ratio_near_the_entire_compact_balanced_face
      K kc κ kp F A B gct fct axes
  refine ⟨U,Uo,KU,c,cp,C,Cp,?_⟩
  intro x xU r rp a b aD bD fs ji As Bs tt rr ell T L
  have Apos:0<A (p x) := a.symm ▸ rp
  have Bpos:0<B (p x) := b.symm ▸ rp
  have neA := Apos.ne'
  have neB := Bpos.ne'
  have as : ContMDiffAt STModel RModel ∞ (fun q=>Real.log (A q)) (p x) :=
    ((Real.contDiffAt_log (n:=∞)).mpr neA).comp_contMDiffAt As
  have bs : ContMDiffAt STModel RModel ∞ (fun q=>Real.log (B q)) (p x) :=
    ((Real.contDiffAt_log (n:=∞)).mpr neB).comp_contMDiffAt Bs
  let tt₀:=fun q:M=>(Real.log (A q)-Real.log (B q))/(2*κ)
  let ll₀:=fun q:M=> -(Real.log (A q)+Real.log (B q))/2
  have negb : ContMDiffAt STModel RModel ∞ (fun q=> -(Real.log (B q))) (p x) :=
    contDiff_id.neg.contDiffAt.comp_contMDiffAt bs
  have ds : ContMDiffAt STModel RModel ∞ (fun q=>Real.log (A q)-Real.log (B q)) (p x) := by
    have e : (fun q:M=>Real.log (A q)-Real.log (B q))=(fun q:M=>Real.log (A q))+(fun q:M=> -(Real.log (B q))) :=
      funext (fun q=>sub_eq_add_neg _ _)
    rw [e]
    exact as.add negb
  have dy : ContMDiffAt STModel RModel ∞ (fun q=>Real.log (A q)+Real.log (B q)) (p x) :=
    as.add bs
  have t₀ : ContMDiffAt STModel RModel ∞ tt₀ (p x) :=
    (contDiff_id.div_const (2*κ)).contDiffAt.comp_contMDiffAt ds
  have l₀ : ContMDiffAt STModel RModel ∞ ll₀ (p x) :=
    (contDiff_id.neg.div_const (2:ℝ)).contDiffAt.comp_contMDiffAt dy
  have N : ell=ᶠ[𝓝 (p x)]ll₀ := by
    filter_upwards [rr,As.continuousAt.eventually (Ioi_mem_nhds Apos),Bs.continuousAt.eventually (Ioi_mem_nhds Bpos)] with q Q qA qB
    have pp:0<A q*B q := mul_pos qA qB
    change -Real.log (ρ q)= -(Real.log (A q)+Real.log (B q))/2
    rw [Q,Real.log_sqrt pp.le,Real.log_mul (ne_of_gt qA) (ne_of_gt qB)]
    ring
  have ts : ContMDiffAt STModel RModel ∞ t (p x) := t₀.congr_of_eventuallyEq tt
  have ls : ContMDiffAt STModel RModel ∞ ell (p x) := l₀.congr_of_eventuallyEq N
  have gT : T=fderiv ℝ (tt₀∘F x) 0 := (tt.comp_tendsto fs.continuousAt).fderiv_eq
  have gL : L=fderiv ℝ (ll₀∘F x) 0 := (N.comp_tendsto fs.continuousAt).fderiv_eq
  have coef : T=(2*κ)⁻¹ • (r⁻¹ • da-r⁻¹ • db) := by
    rw [gT]
    exact c30rTod5_true_log_two_axis_derivative (A∘F x) (B∘F x) da db r κ rp a b aD bD
  have nz:T≠0 := by
    intro zero
    have v := congrArg (fun L:(ℝ×ℝ×Y)→L[ℝ]ℝ=>L (1,(0,0))) (coef.symm.trans zero)
    change (2*κ)⁻¹*(r⁻¹*1-r⁻¹*0)=0 at v
    rw [mul_one,mul_zero,sub_zero] at v
    exact (ne_of_gt (mul_pos (inv_pos.mpr (mul_pos zero_lt_two kp)) (inv_pos.mpr rp))) v
  refine ⟨ts,ls,nz,?_⟩
  rw [gT,gL]
  exact raw x xU r rp a b aD bD

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_balanced_two_axis_reader_gives_actual_scalar_regularity_and_uniform_relative_clock_prices
