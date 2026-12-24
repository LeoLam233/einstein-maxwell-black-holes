import integration_tod3.RestActualOuterCutoffPhysicalPairing
import integration_tod3.RestActualOrderedOuterShells

/-! Same actual outer flux and ordered smooth cutoffs are produced
without assuming that the original maximal section has no inner
ends. The cutoffs are meant to be multiplied by the real inner
cutoffs only when the finite end Stokes argument is invoked. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_outer_flux_exhaustion_keeps_geometric_deep_tail
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
    {A : ActualSpatialMetricAtlas Y} (W : RestActualSpatialDivergenceField A)
    (p : Y) (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (R m : ℝ) (J : Ix3→SpaceModel→ℝ) (Jc : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (endChart : restActualExteriorOpen R⊆(A.chart p).target)
    (closedTail : ∀ a>R,IsClosed {x : Y | x∈(A.chart p).source∧a≤‖A.chart p x‖})
    (native : ∀ y∈(A.chart p).target,∀ i,J i y=
      actualHorizontalChartDensity (A.metric p) y*W.vector p y i)
    (L : Tendsto (restActualExteriorAngularFlux J) atTop (𝓝 m)) :
    ∃ φ : ℕ→Y→ℝ,∃ C : ℕ→Set Y,∃ f : ℕ→ℝ,∃ b : ℕ→ℝ,
      (∀ n,R<b n) ∧
      (∀ n,C n⊆{x : Y | x∈(A.chart p).source ∧ R<‖A.chart p x‖}) ∧
      (∀ n x,x∈(A.chart p).source→b n≤‖A.chart p x‖→φ n x=0) ∧
      (∀ n,IsClosed (C n)) ∧ (∀ n x,x∉C n→φ n x=1) ∧
      (∀ n,restActualSpatialWrittenSmooth A (φ n)) ∧ (∀ n x,0≤φ n x ∧ φ n x≤1) ∧
      (∀ i j,i≤j→∀ x,φ i x≤φ j x) ∧ (∀ x,∃ n,φ n x=1) ∧
      (∀ n,Integrable (W.pairing (φ n)) A.volume) ∧
      (∀ n,(∫ x,W.pairing (φ n) x ∂A.volume)= -f n) ∧ Tendsto f atTop (𝓝 m) := by
  let e := A.chart p
  obtain ⟨a,b,Ha,ab,disjoint,flux⟩ := rest_actual_choose_ordered_outer_shells R m J Jc L
  let C := fun n=>{x : Y | x∈e.source ∧ a n≤‖e x‖}
  have HC (n : ℕ) := rest_actual_outer_radial_cutoff_without_excluding_inner_ends A p smooth
    (a n) (b n) (ab n).2.1 (ab n).2.2 (closedTail (a n) (ab n).1)
  choose φ Hφ using HC
  have off (n : ℕ) (x : Y) (hx : x∉e.source) :
      φ n=ᶠ[𝓝 x](fun _=>(1:ℝ)) := (Hφ n).2.2.2.1 x (fun H=>hx H.1)
  have read (n : ℕ) (x : Y) (hx : x∈e.source) :
      φ n x=1-actualMPRadialRise (a n) (b n) ‖e x‖ := by
    have E := ((Hφ n).2.2.1 (e x) (e.map_source hx)).eq_of_nhds
    change φ n (e.symm (e x))=1-actualMPRadialRise (a n) (b n) ‖e x-(0:SpaceModel)‖ at E
    rwa [e.left_inv hx,sub_zero] at E
  have mono (i j : ℕ) (hij : i≤j) (x : Y) : φ i x≤φ j x := by
    rcases hij.eq_or_lt with rfl|hh
    · rfl
    by_cases hx : x∈e.source
    · by_cases h : ‖e x‖≤a j
      · rw [read j x hx,actual_MP_rise_zero _ _ _ (ab j).2.2 h,sub_zero]
        exact ((Hφ i).2.1 x).2
      · have B : b i≤‖e x‖ := (disjoint i j hh).trans (le_of_not_ge h)
        rw [read i x hx,actual_MP_rise_one _ _ _ (ab i).2.2 B,sub_self]
        exact ((Hφ j).2.1 x).1
    · rw [(off i x hx).eq_of_nhds,(off j x hx).eq_of_nhds]
  have cover (x : Y) : ∃ n,φ n x=1 := by
    by_cases hx : x∈e.source
    · obtain ⟨n,h⟩ := (Ha.eventually_ge_atTop ‖e x‖).exists
      exact ⟨n,by rw [read n x hx,actual_MP_rise_zero _ _ _ (ab n).2.2 h,sub_zero]⟩
    · exact ⟨0,(off 0 x hx).eq_of_nhds⟩
  have shell (n : ℕ) : restActualExteriorAnnulus (a n) (b n)⊆e.target :=
    fun x hx=>endChart ((ab n).1.trans_le hx.1)
  have pZ (n : ℕ) (x : Y) (hx : x∉e.source) : W.pairing (φ n) x=0 :=
    W.pairing_zero_of_locally_constant (φ n) x 1 (off n x hx)
  have Int (n : ℕ) : Integrable (W.pairing (φ n)) A.volume :=
    rest_actual_outer_pairing_integrable_on_its_true_compact_shell W p (φ n) (Hφ n).1
      (a n) (b n) (ab n).2.1 (ab n).2.2 (shell n) (Hφ n).2.2.1 (pZ n)
  refine ⟨φ,C,(fun n=>restActualExteriorAngularAverage J (a n) (b n)),b,
    (fun n=>(ab n).1.trans (ab n).2.2),
    (fun n x hx=>⟨hx.1,(ab n).1.trans_le hx.2⟩),
    (fun n x hx h=> (Hφ n).2.2.2.2 x hx h),
    fun n=>closedTail _ (ab n).1,fun n x hx=>((Hφ n).2.2.2.1 x hx).eq_of_nhds,
    fun n=>(Hφ n).1,fun n=>(Hφ n).2.1,mono,cover,Int,?_,flux⟩
  intro n
  exact rest_actual_native_end_cutoff_pairing_reads_same_shell W p (φ n) (Hφ n).1
    R (a n) (b n) (ab n).1 (ab n).2.1 (ab n).2.2 J Jc (shell n) native (Hφ n).2.2.1 (pZ n)

#print axioms rest_mass_actual_outer_flux_exhaustion_keeps_geometric_deep_tail
end
end EMClassification.Tod3.RestHarmonic
