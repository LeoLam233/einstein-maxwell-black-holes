import integration_tod3.RestActualOuterFiniteEndWindow
import integration_tod3.RestActualAtlasLapseCaccioppoliPair

/-! Multiply the actual physical Jacobi current by a nonnegative gate of
its measured lapse, and then use the existing true ADM radial cutoffs.
On each inner end the gate is zero as a germ; on every outer derivative
shell it is exactly one.  The compact Stokes test consequently needs no
bound on the derivatives or volume of any original inner end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_mass_the_same_gated_physical_current_pays_its_exact_outer_flux_on_compact_remainders
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y]
    [IsManifold CutModel ∞ Y] {A : ActualSpatialMetricAtlas Y}
    (W : RestActualSpatialDivergenceField A)
    (compat : ∀ u : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u → restActualSpatialWrittenSmooth A u)
    (g : Y→ℝ) (gs : restActualSpatialWrittenSmooth A g)
    (g0 : ∀ x,0≤g x) (W0 : ∀ x,0≤W.divergence x)
    (pair0 : ∀ x,0≤W.pairing g x)
    (χ : ℕ→Y→ℝ) (χs : ∀ n,restActualSpatialWrittenSmooth A (χ n))
    (χrange : ∀ n x,0≤χ n x ∧ χ n x≤1)
    (χmono : ∀ n k,n≤k→∀ x,χ n x≤χ k x)
    (cover : ∀ x,∃ n,χ n x=1)
    (K : ℕ→Set Y) (Kc : ∀ n,IsCompact (K n))
    (off : ∀ n x,x∉K n→
      (χ n=ᶠ[𝓝 x](fun _=>(0:ℝ))) ∨ (g=ᶠ[𝓝 x](fun _=>(0:ℝ))))
    (outer : ∀ n x,g x=1 ∨ W.pairing (χ n) x=0)
    (χI : ∀ n,Integrable (W.pairing (χ n)) A.volume)
    (f : ℕ→ℝ) (m : ℝ)
    (pay : ∀ n,(∫ x,W.pairing (χ n) x ∂A.volume)= -f n)
    (lim : Tendsto f atTop (𝓝 m)) :
    Integrable (W.cutoff g gs).divergence A.volume ∧
      (∫ x,(W.cutoff g gs).divergence x ∂A.volume)=m := by
  let V := W.cutoff g gs
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have E0 (x : Y) : 0≤V.divergence x := add_nonneg (mul_nonneg (g0 x) (W0 x)) (pair0 x)
  have pv (n : ℕ) (x : Y) : V.pairing (χ n) x=W.pairing (χ n) x := by
    let e := A.chart x
    have r : V.pairing (χ n) x=g x*W.pairing (χ n) x := by
      change fderiv ℝ (χ n ∘ e.symm) (e x)
        (g (e.symm (e x)) • W.vector x (e x)) = _
      rw [e.left_inv (A.memSource x),map_smul,smul_eq_mul] <;> rfl
    rw [r]
    rcases outer n x with h|h <;> simp only [h,one_mul,mul_zero]
  have out (n : ℕ) (x : Y) (hx : x∉K n) :
      χ n x*V.divergence x=0 ∧
      (V.cutoff (χ n) (χs n)).divergence x=0 ∧
      (V.cutoff (χ n) (χs n)).vector x (A.chart x x)=0 := by
    let e := A.chart x
    have e0 := e.left_inv (A.memSource x)
    rcases off n x hx with h|h
    · have h0 := h.eq_of_nhds
      have hp := V.pairing_zero_of_locally_constant (χ n) x 0 h
      have v0 : (V.cutoff (χ n) (χs n)).vector x (A.chart x x)=0 := by
        change χ n (e.symm (e x)) • V.vector x (e x)=0
        rw [e0,h0,zero_smul]
      exact ⟨by rw [h0,zero_mul], by
        change χ n x*V.divergence x+V.pairing (χ n) x=0
        rw [h0,hp,zero_mul,zero_add],v0⟩
    · have h0 := h.eq_of_nhds
      have hp := W.pairing_zero_of_locally_constant g x 0 h
      have vd : V.divergence x=0 := by
        change g x*W.divergence x+W.pairing g x=0
        rw [h0,hp,zero_mul,zero_add]
      have vv : V.vector x (e x)=0 := by
        change g (e.symm (e x)) • W.vector x (e x)=0
        rw [e0,h0,zero_smul]
      have vp : V.pairing (χ n) x=0 := by
        change fderiv ℝ (χ n ∘ e.symm) (e x) (V.vector x (e x))=0
        rw [vv,map_zero]
      exact ⟨by rw [vd,mul_zero], by
        change χ n x*V.divergence x+V.pairing (χ n) x=0
        rw [vd,vp,mul_zero,zero_add],by
        change χ n (e.symm (e x)) • V.vector x (e x)=0
        rw [vv,smul_zero]⟩
  have I (n : ℕ) : Integrable (fun x=>χ n x*V.divergence x) A.volume := by
    have C := (rest_actual_native_written_smooth_is_continuous (χ n) (χs n)).mul V.divContinuous
    apply C.integrable_of_hasCompactSupport
    apply (Kc n).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (Kc n).isClosed
    intro x hx
    by_contra bad
    exact hx (out n x bad).1
  have F (n : ℕ) : (∫ x,χ n x*V.divergence x ∂A.volume)=f n := by
    have J := (V.cutoff (χ n) (χs n)).compact_actual_divergence_zero compat
      (K n) (Kc n) (fun x hx=>(out n x hx).2)
    change (∫ x,χ n x*V.divergence x+V.pairing (χ n) x ∂A.volume)=0 at J
    have ep : V.pairing (χ n)=W.pairing (χ n) := funext (pv n)
    rw [ep,integral_add (I n) (χI n),pay n] at J
    linarith only [J]
  exact rest_mass_actual_nondecreasing_smooth_test_exhaustion A.volume χ
    (fun n=>(rest_actual_native_written_smooth_is_continuous (χ n) (χs n)).measurable)
    (fun n x=>(χrange n x).1) (fun n x=>(χrange n x).2) χmono cover V.divergence
    V.divContinuous.measurable E0 I m (lim.congr (fun n=>(F n).symm))

#print axioms rest_mass_the_same_gated_physical_current_pays_its_exact_outer_flux_on_compact_remainders
end
end EMClassification.Tod3.RestHarmonic
