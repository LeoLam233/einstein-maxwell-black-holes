import integration_tod3.SpinActualMarkedCompactRayAtInfinity
import integration_tod3.SpinAnnulusBudget

/-! Actual compact-test radial transfer in C30R (spin-error) and
L4960–4995. An exceptional zero-measure set of rays is allowed by
Fubini. Angular/radial measures are kept explicit; the endpoint
zero comes from the very same original marked compact test. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem actual_marked_compact_test_full_radial_annulus_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (ψK : IsCompact (F.sectionSupport ψ)) (n : ℕ)
    (γ : Y×ℝ→M) (hs : ∀ a,∀ᶠ t in atTop,D.height (γ (a,t))=t)
    (s₀ M₀ : ℝ) (electric v dv : Y→ℝ→ℝ)
    (Ec : ∀ a,Continuous (electric a))
    (Edev : ∀ a,IntegrableOn (fun t=>electric a t-1) (Ici s₀))
    (Eprice : ∀ a,(∫ t in Ici s₀,|electric a t-1|)≤M₀)
    (dvC : ∀ a,Continuous (dv a)) (dvEv : ∀ a t,HasDerivAt (v a) (dv a t) t)
    (read : ∀ a t,s₀≤t→v a t=F.markedPhysicalSpinRegularizer (D.markedRegularizer n) ψ (γ (a,t))) :
    let τ := D.markedRegularizer n
    let w := F.markedPhysicalSpinRegularizer τ ψ
    let r := fun (a : Y×ℝ)=>2*dv a.1 a.2-v a.1 a.2*electric a.1 a.2
    let top := μ.prod (volume.restrict (Ioi s₀))
    let ann := μ.prod (volume.restrict (Ioc s₀ (s₀+1)))
    Integrable (fun a=>(w (γ a))^2) ann →
    Integrable (fun a=>(r a)^2) top →
    (∫ a,(w (γ a))^2 ∂ann)≤(Real.exp (2*M₀)/4)*(∫ a,(r a)^2 ∂top) := by
  intro τ w r top ann W R
  let C := Real.exp (2*M₀)/4
  have cn : 0≤C := by unfold C; positivity
  have lim (a : Y) : Tendsto (fun t=>v a t/spinRayIntegratingFactor s₀ (electric a) t) atTop (𝓝 0) := by
    apply (actual_marked_compact_test_has_zero_original_ray_amplitude D F ψ ψK n (fun t=>γ (a,t))
      (hs a) s₀ (electric a) (Ec a) ((Edev a).mono_set Ioi_subset_Ici_self)).congr'
    filter_upwards [eventually_ge_atTop s₀] with t h
    rw [read a t h]
  have P (a : Y) (R₀ : IntegrableOn (fun t=>(r (a,t))^2) (Ioi s₀)) (t : ℝ)
      (ht : t∈Ioc s₀ (s₀+1)) :
      (w (γ (a,t)))^2≤C*(∫ l in Ioi s₀,(r (a,l))^2) := by
    let g := fun l=>(r (a,l))^2
    have sub : Ioi t⊆Ioi s₀ := fun l hl=>ht.1.trans hl
    have L := spin_radial_actual_limit_bound (Ec a) (Edev a) (Eprice a) ht.1.le
      (dvC a) (dvEv a) (R₀.mono_set sub) (lim a)
    have E : (v a t)^2≤C*(∫ l in Ioi t,g l) := by simpa only [mul_zero,sub_zero] using L
    rw [←show v a t=w (γ (a,t)) from read a t ht.1.le]
    exact E.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set R₀ (ae_of_all _ (fun _=>sq_nonneg _)) (ae_of_all volume (fun _ h=>sub h))) cn)
  change Integrable (fun a=>(w (γ a))^2) (μ.prod (volume.restrict (Ioc s₀ (s₀+1)))) at W
  change Integrable (fun a=>(r a)^2) (μ.prod (volume.restrict (Ioi s₀))) at R
  change (∫ a,(w (γ a))^2 ∂(μ.prod (volume.restrict (Ioc s₀ (s₀+1)))))≤
    C*(∫ a,(r a)^2 ∂(μ.prod (volume.restrict (Ioi s₀))))
  rw [integral_prod _ W,integral_prod _ R,←integral_const_mul]
  have hl : (volume : Measure ℝ).real (Ioc s₀ (s₀+1))=1 := by
    simp [measureReal_def,Real.volume_Ioc]
  apply integral_mono_ae W.integral_prod_left (R.integral_prod_left.const_mul C)
  filter_upwards [W.prod_right_ae,R.prod_right_ae] with a aW aR
  have c : IntegrableOn (fun _ : ℝ=>C*(∫ l in Ioi s₀,(r (a,l))^2)) (Ioc s₀ (s₀+1)) :=
    (intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1
  have Q := setIntegral_mono_on aW c measurableSet_Ioc (P a aR)
  simpa [setIntegral_const,hl] using Q

#print axioms actual_marked_compact_test_full_radial_annulus_bound
end
end EMClassification.Tod3.SpinEnd