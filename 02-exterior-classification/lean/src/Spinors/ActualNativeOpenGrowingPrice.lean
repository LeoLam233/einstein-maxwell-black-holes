import integration_tod3.SpinActualNativeAsymptoticDiracSource
import integration_tod3.SpinActualGrowingNativeOpenConformal

/-! The grower estimates need no smooth or positive extension across
the interior of the Cartesian end. All coefficients and derivatives
fed to the uniform Dirac estimate are the same physical open germs. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

theorem actual_native_open_asymptotic_unit_Dirac_price
    {I : Type*} {l : Filter I} (Ω : Set SpaceModel) (O : IsOpen Ω)
    (h : SpatialCov2) (p : I→Ω)
    (near : Tendsto (fun k i j=>h (p k).val i j) l (𝓝 actualSpinIdentitySlots))
    (hd : ∀ k,DifferentiableAt ℝ (fun y i j=>h y i j) (p k).val)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) :
    ∃ C>0,∀ᶠ k in l,actualSpinFiberNorm
      (actualNativeCovariantDirac h (fun _=>actualNativeDistinguishedUnitSpin) (p k).val)≤
      C*actualNativeMetricAxisJetCost h (p k).val := by
  classical
  let g : SpatialCov2 := fun y=>if y∈Ω then h y else (1:SpinRealMatrix)
  have E (k : I) : g=ᶠ[𝓝 (p k).val]h :=
    (O.eventually_mem (p k).prop).mono (fun y hy=>ite_eq_left hy)
  have J (k : I) : DifferentiableAt ℝ (fun y i j=>g y i j) (p k).val := by
    have Q : (fun y i j=>g y i j)=ᶠ[𝓝 (p k).val](fun y i j=>h y i j) :=
      (E k).mono fun _ z=>funext (fun a=>funext (fun b=>congrFun (congrFun z a) b))
    exact (hd k).congr_of_eventuallyEq Q
  have sg (y : SpaceModel) (i j : Ix3) : g y i j=g y j i := by
    by_cases hy : y∈Ω
    · simpa only [g,ite_eq_left hy] using sy y hy i j
    · simp only [g,ite_eq_right hy,Matrix.one_apply]
      by_cases e : i=j <;> simp [e,eq_comm]
  have pg (y : SpaceModel) (v : Tangent) (hv : v≠0) : 0<spinPhysicalQuadratic (g y) v := by
    by_cases hy : y∈Ω
    · simpa only [g,ite_eq_left hy] using po y hy v hv
    · obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
        by_contra! Q
        exact hv (funext Q)
      have E (a : Ix3) : (∑ b,(1:SpinRealMatrix) a b*v a*v b)=(v a)^2 := by
        rw [Finset.sum_eq_single a]
        · simp [pow_two]
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      change 0<spinPhysicalQuadratic (if y∈Ω then h y else (1:SpinRealMatrix)) v
      rw [ite_eq_right hy,spinPhysicalQuadratic]
      simp only [E]
      exact (sq_pos_of_ne_zero hi).trans_le
        (Finset.single_le_sum (fun b _=>sq_nonneg (v b)) (Finset.mem_univ i))
  have n : Tendsto (fun k i j=>g (p k).val i j) l (𝓝 actualSpinIdentitySlots) := by
    apply near.congr
    intro k
    simp [g,(p k).prop]
  obtain ⟨C,C₀,Q⟩ := actual_native_asymptotic_unit_Dirac_price g (fun k=>(p k).val) n J sg pg
  refine ⟨C,C₀,Q.mono (fun k hk=>?_ )⟩
  rw [actual_native_spin_Dirac_metric_germ (E k),actual_native_metric_axis_jet_same_open_germ (E k)] at hk
  exact hk

theorem actual_native_open_growing_Dirac_is_same_conformal_metric_jet
    {I : Type*} {l : Filter I} (Ω : Set SpaceModel) (O : IsOpen Ω)
    (h : SpatialCov2) (Λ χ : SpaceModel→ℝ) (p : I→Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (Ls : ContDiffOn ℝ ∞ Λ Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Lp : ∀ y∈Ω,0<Λ y)
    (near : Tendsto (fun k i j=>nativeSpinConformalMetric h Λ (p k).val i j) l
      (𝓝 actualSpinIdentitySlots))
    (q : I→ℝ)
    (price : ∀ᶠ k in l,actualNativeMetricAxisJetCost (nativeSpinConformalMetric h Λ) (p k).val≤q k)
    (far : ∀ᶠ k in l,∀ᶠ y in 𝓝 (p k).val,χ y=1) :
    ∃ C>0,∀ᶠ k in l,
      sqSpin (actualNativeGrowingSpinCut χ Λ (p k).val)=(Λ (p k).val)^2 ∧
      actualSpinFiberNorm (actualNativeCovariantDirac h (actualNativeGrowingSpinCut χ Λ)
        (p k).val)≤C*((Λ (p k).val)^2*q k) := by
  let g := nativeSpinConformalMetric h Λ
  have gd (k : I) : DifferentiableAt ℝ (fun y a b=>g y a b) (p k).val := by
    apply (contDiffAt_pi.2 (fun a=>contDiffAt_pi.2 (fun b=>?_))).differentiableAt
      (show (∞ : WithTop ENat)≠0 by simp)
    exact (((Ls.pow 2).mul (H a b)) _ (p k).prop).contDiffAt (O.mem_nhds (p k).prop)
  have sg (y : SpaceModel) (hy : y∈Ω) (a b : Ix3) : g y a b=g y b a := by
    change (Λ y)^2*h y a b=(Λ y)^2*h y b a
    rw [sy y hy a b]
  have gp (y : SpaceModel) (hy : y∈Ω) :=
    actual_native_spin_conformal_metric_positive (h y) (Λ y) (Lp y hy) (po y hy)
  obtain ⟨C,C₀,Q⟩ := actual_native_open_asymptotic_unit_Dirac_price Ω O g p near gd sg gp
  refine ⟨C,C₀,?_⟩
  filter_upwards [Q,price,far] with k hk kp kf
  let x := (p k).val
  have eq : actualNativeGrowingSpinCut χ Λ=ᶠ[𝓝 x]actualNativeGrowingSpin Λ :=
    kf.mono (fun y hy=>by simp [actualNativeGrowingSpinCut,hy])
  have form := actual_native_open_growing_conformal_source Ω O h Λ H Ls sy po Lp x (p k).prop
  rw [actual_native_Dirac_spinor_germ h x _ _ eq]
  change sqSpin (actualNativeGrowingSpinCut χ Λ x)=(Λ x)^2 ∧
    actualSpinFiberNorm (actualNativeCovariantDirac h (actualNativeGrowingSpin Λ) x)≤C*((Λ x)^2*q k)
  refine ⟨?_,?_⟩
  · rw [eq.eq_of_nhds,actual_native_growing_spin_squared_norm]
  · rw [form]
    change actualSpinFiberNorm ((((Λ x)^2:ℝ):ℂ) •
      actualNativeCovariantDirac g (fun _=>actualNativeDistinguishedUnitSpin) x)≤_
    rw [actual_spin_fiber_norm_smul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left kp C₀.le))
      (sq_nonneg _)).trans_eq ?_
    ring

#print axioms actual_native_open_asymptotic_unit_Dirac_price
#print axioms actual_native_open_growing_Dirac_is_same_conformal_metric_jet
end
end EMClassification.Tod3.SpinClifford
