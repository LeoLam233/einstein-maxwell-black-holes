import integration_tod3.SpinActualGrowingRimSameMarkedCurrent

/-! Same registered growing-spinor boundary limit. The scalar
switch and both spin currents are fixed before exhaustion. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix SpinClifford SpinRegularization
  PairedGeometry RestHarmonic SwitchedFlux SpinRigidity
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_registered_growing_rim_boundary_limit
    {I : Type*} {l : Filter I}
    (F G : ActualC30RMarkedSpinLift A) (τ υ t s Λ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (ζ : ∀ x,G.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (Z : G.SmoothSection ζ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (υS : ActualC30RMarkedSpinLift.SmoothRealScalar A υ) (υ₀ : ∀ x,0<υ x)
    (ts : restActualSpatialWrittenSmooth A t) (ss : restActualSpatialWrittenSmooth A s)
    (E ZF : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : I→M) (σ : I→ℝ)
    (germ : ∀ᶠ k in l,
      x k∈(A.chart (p k)).source ∧ (σ k=1 ∨ σ k= -1) ∧
      F.coframe (p k)=ᶠ[𝓝 (A.chart (p k) (x k))]
        (fun y=>actualPhysicalOrientedSpinCoframe (σ k) (A.metric (p k) y)))
    (off : ∀ᶠ k in l,x k∉G.sectionSupport ζ)
    (sqGerm : ∀ᶠ k in l,(fun w=>F.squaredNorm (ψ ((A.chart (p k)).symm w)))=ᶠ[𝓝 (A.chart (p k) (x k))]
      (fun w=>(Λ ((A.chart (p k)).symm w))^2))
    (Λd : ∀ᶠ k in l,DifferentiableAt ℝ (Λ ∘ (A.chart (p k)).symm) (A.chart (p k) (x k)))
    (Λlim : Tendsto (Λ ∘ x) l atTop)
    (τlim : Tendsto (τ ∘ x) l (𝓝 0))
    (υlim : Tendsto (υ ∘ x) l (𝓝 0))
    (tb : ∀ᶠ k in l,t (x k)≤4/5)
    (B Cp Cm H : ℝ) (B₀ : 0≤B)
    (ep : ∀ᶠ k in l,|E.pairing s (x k)-ZF.pairing s (x k)/2|≤Cp)
    (em : ∀ᶠ k in l,|E.pairing s (x k)+ZF.pairing s (x k)/2|≤Cm) :
    let P := fun k=>A.chart (p k)
    let h := fun k=>A.metric (p k)
    let y := fun k=>P k (x k)
    let d := fun k=>actualNativeFrameD (h k) (s ∘ (P k).symm) (y k)
    let dΛ := fun k=>dot (d k) (actualNativeFrameD (h k) (Λ ∘ (P k).symm) (y k))
    let z := fun k=>markedSpinWrittenUnoriented F ψ (p k) (σ k)
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let w := G.markedPhysicalSpinRegularizer υ ζ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := G.markedSpinEnergyDivergenceField υ ζ υS υ₀ Z smooth sym
    let W := actualPairedWrittenPhysicalSwitch v w t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1 ts E ZF sym tr
    (∀ᶠ k in l,|dΛ k/Λ (x k)|≤H) →
    Tendsto (fun k=>Λ (x k)*(E.pairing s (x k)-ZF.pairing s (x k)/2)-dΛ k) l (𝓝 0) →
    (∀ᶠ k in l,dot (d k) (d k)≤B^2) →
    Tendsto (fun k=>Real.sqrt (sqSpin (actualNativeCovariantDirac (h k) (z k) (y k)))) l (𝓝 0) →
    Tendsto (fun k=>actualPhysicalPairedCutoffBoundary W J K s (x k)) l (𝓝 0) := by
  intro P h y d dΛ z v w J K W dlog er ds dir
  have read : ∀ᶠ k in l,sqSpin (z k (y k))=(Λ (x k))^2 ∧
      (v (x k))^2=(f ((Λ (x k))^2) (τ (x k)))^2 ∧
      (w (x k))^2=υ (x k) ∧
      actualPhysicalPairedCutoffBoundary W J K s (x k)=
        pairedNormalFlux ((v (x k))^2) ((w (x k))^2) (t (x k)) (E.pairing s (x k)) (ZF.pairing s (x k))-
          (1/(f (sqSpin (z k (y k))) (τ (x k)))^2)*
            (2*Λ (x k)*dΛ k+2*hRe (clV (d k) (actualNativeCovariantDirac (h k) (z k) (y k))) (z k (y k))) := by
    filter_upwards [germ,off,sqGerm,Λd] with k g o S D
    exact actual_marked_growing_rim_current_exact_same_book F G τ υ t s Λ ψ ζ Ψ Z τS τ₀ υS υ₀
      ts ss E ZF sym pos tr smooth (p k) (x k) g.1 (σ k) g.2.1 g.2.2 o S D
  have V : Tendsto (fun k=>(w (x k))^2) l (𝓝 0) := υlim.congr' (read.mono fun _ q=>q.2.2.1.symm)
  have T := actual_growing_full_height_difference_tends_zero (Λ ∘ x) (τ ∘ x)
    (fun k=>(v (x k))^2) (fun k=>(w (x k))^2) (t ∘ x) (fun k=>E.pairing s (x k))
    (fun k=>ZF.pairing s (x k)) dΛ (fun k=>z k (y k)) (fun k=>actualNativeCovariantDirac (h k) (z k) (y k)) d
    Λlim τlim V tb (Eventually.of_forall fun _=>sq_nonneg _) (read.mono fun _ q=>⟨q.1,q.2.1⟩)
    (Eventually.of_forall fun k=>τ₀ (x k)) Cp Cm B H B₀ ep em dlog er ds dir
  exact T.congr' (read.mono fun _ q=>q.2.2.2.symm)

variable {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]

def ActualSpinEndHeightCover.markedEndFilter (D : ActualSpinEndHeightCover M I) (i : I) : Filter M :=
  𝓟 (D.tail i) ⊓ Filter.comap (D.depth i) atTop

omit [Fintype I] in
theorem ActualSpinEndHeightCover.eventually_on_same_marked_end
    (D : ActualSpinEndHeightCover M I) (i : I) (P : M→Prop) :
    (∀ᶠ x in D.markedEndFilter i,P x) ↔ ∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→P x := by
  rw [markedEndFilter,inf_comm,Filter.eventually_inf_principal,Filter.eventually_comap,Filter.eventually_atTop]
  constructor
  · rintro ⟨R,h⟩
    exact ⟨R,fun x xt xr=>h _ xr _ rfl xt⟩
  · rintro ⟨R,h⟩
    exact ⟨R,fun _ r x hx xt=>h x xt (hx ▸ r)⟩

omit [Fintype I] in
theorem ActualSpinEndHeightCover.same_marked_end_limit_uniform
    (D : ActualSpinEndHeightCover M I) (i : I) (f : M→ℝ)
    (L : Tendsto f (D.markedEndFilter i) (𝓝 0)) :
    ∀ ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→|f x|≤ε := by
  intro ε ep
  obtain ⟨R,e⟩ := (D.eventually_on_same_marked_end i _).1 (Metric.tendsto_nhds.mp L ε ep)
  exact ⟨R,fun x hx hr=>by simpa only [Real.dist_eq,sub_zero] using (e x hx hr).le⟩

#print axioms actual_registered_growing_rim_boundary_limit
#print axioms ActualSpinEndHeightCover.eventually_on_same_marked_end
#print axioms ActualSpinEndHeightCover.same_marked_end_limit_uniform
end
end EMClassification.Tod3.SpinEnd