import C30RTod5EachObservedRoomOfOneFixedSharpFillingReturnsItsOwnNativeLimitR2
import C30RLead14UniformPhysicalHeightsR4

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology BoundedContinuousFunction ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [CompactSpace B]

/-- The family is equicontinuous for the genuine compact Arzelà–
Ascoli theorem: after a point-dependent index use the stationary
slope bound, and before it use the actual finitely many continuous
heights. No uniform rate on an artificially fixed grid is needed. -/
private theorem c30rTod5_unchanged_true_filled_heights_with_late_local_slope_are_equicontinuous
    (u : ℕ→B→ᵇℝ)
    (tail : ∀ x : B,∀ ε>0,∃ N : ℕ,∀ᶠ y in 𝓝 x,∀ n≥N,dist (u n y) (u n x)<ε) :
    Equicontinuous (fun f : {g : B→ᵇℝ // g∈range u} => (f.val : B→ℝ)) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε εp
  obtain ⟨N,L⟩ := tail x ε εp
  have before (i : ℕ) : ∀ᶠ y in 𝓝 x,∀ n < i,dist (u n y) (u n x)<ε := by
    induction i with
    | zero => exact Eventually.of_forall (by simp)
    | succ i IH =>
      have J : ∀ᶠ y in 𝓝 x,dist (u i y) (u i x)<ε :=
        (u i).continuous.continuousAt.tendsto.eventually (ball_mem_nhds _ εp)
      filter_upwards [J,IH] with y A H
      intro n hn
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with k|rfl
      · exact H n k
      · exact A
  filter_upwards [L,before N] with y Y By
  rintro ⟨f,rf⟩
  obtain ⟨n,rfl⟩ := rf
  rw [dist_comm]
  by_cases nN : N≤n
  · exact Y n nN
  · exact By n (lt_of_not_ge nN)

/-- The original finite comparison rooms on the whole genuine
compact double give the full fixed-filling compact limit, including
on the cap bands, by one uniform physical height and its own
native moving-jet germs. The angular bound in each room is a bound
of the same finite physical normal; ordinary original-coordinate
slope bounds are derived only after excluding zero Killing lapse. -/
theorem c30rTod5_the_actual_full_compact_comparison_cover_produces_the_same_uniform_filled_maximal_limit_with_all_its_native_jet_germs
    (A : ActualSpatialMetricAtlas B) (D : ℝ→ActualFillingNativeADMAtlas A) (u : ℕ→B→ᵇℝ)
    (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s)) (lo hi : ℝ)
    (H : ∀ n x,u n x∈Icc lo hi)
    (C : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(D (t n)).pressureAdmissible 0 (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A (D (t n)) 0 (u n)=0)
    (rooms : ∀ p y,y∈(A.chart p).target→
      ∃ (V : Set SpaceModel) (N : ℕ),IsOpen V ∧ V⊆(A.chart p).target ∧
        Nonempty (C30RTod5SharpCoreComparisonOrbitRoom
          (fun a=>(D a).metricAt 0 p) t (fun n=>u n∘(A.chart p).symm) s y V N)) :
    ∃ (w : B→ᵇℝ) (d : ℕ→ℕ),StrictMono d ∧ Tendsto (u∘d) atTop (𝓝 w) ∧
      ∀ p y,y∈(A.chart p).target→
        Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (D s) (u∘d) p y) := by
  have bundle (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (∃ (r : ℝ) (l : NNReal),0<r ∧ ball y r⊆(A.chart p).target ∧
        ∀ᶠ n in atTop,LipschitzOnWith l (u n∘(A.chart p).symm) (ball y r)) ∧
      ∀ (d : ℕ→ℕ),StrictMono d→∀ a,
        Tendsto (fun n=>u (d n) ((A.chart p).symm y)) atTop (𝓝 a)→
        Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (D s) (u∘d) p y) := by
    obtain ⟨V,N,Vo,VT,R⟩ := rooms p y Y
    exact c30rTod5_the_actual_fixed_filling_observer_produces_its_own_native_slope_and_moving_maximal_germs
      A D t s ts u C P Z p y V Vo VT N lo hi (fun n _ a _=>H n ((A.chart p).symm a)) R
  have tail (p : B) (ε : ℝ) (εp : 0<ε) :
      ∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε := by
    let e := A.chart p
    let y := e p
    have P₀ : p∈e.source := A.memSource p
    obtain ⟨r,l,rp,_,E⟩ := (bundle p y (e.map_source P₀)).1
    obtain ⟨N,EN⟩ := eventually_atTop.mp E
    have eC : Tendsto e (𝓝 p) (𝓝 y) :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds P₀)).tendsto
    have dC : Tendsto (fun q=>(l:ℝ)*dist (e q) y) (𝓝 p) (𝓝 0) := by
      simpa only [dist_self,mul_zero] using
        ((tendsto_const_nhds (x:=(l:ℝ))).mul (eC.dist (tendsto_const_nhds (x:=y))))
    refine ⟨N,?_⟩
    filter_upwards [e.open_source.mem_nhds P₀,eC.eventually (ball_mem_nhds y rp),
      dC.eventually_lt_const εp] with q Q qR qD
    intro n Nn
    have b := (EN n Nn).dist_le_mul (e q) qR y (mem_ball_self rp)
    change dist (u n (e.symm (e q))) (u n (e.symm (e p)))≤(l:ℝ)*dist (e q) y at b
    rw [e.left_inv Q,e.left_inv P₀] at b
    exact b.trans_lt qD
  let K : Set (B→ᵇℝ) := range u
  have eq := c30rTod5_unchanged_true_filled_heights_with_late_local_slope_are_equicontinuous u tail
  have Kc := BoundedContinuousFunction.arzela_ascoli (Icc lo hi) isCompact_Icc K
    (fun f x F=>by obtain ⟨n,rfl⟩ := F; exact H n x) eq
  obtain ⟨w,_,d,dm,dL⟩ := Kc.tendsto_subseq (x:=u) (fun n=>subset_closure (mem_range_self n))
  refine ⟨w,d,dm,dL,?_⟩
  intro p y Y
  let b := (A.chart p).symm y
  have ev : Continuous (fun f : B→ᵇℝ=>f b) :=
    (BoundedContinuousFunction.evalCLM (𝕜:=ℝ) b).continuous
  exact (bundle p y Y).2 d dm (w b) (ev.continuousAt.tendsto.comp dL)

#print axioms c30rTod5_the_actual_full_compact_comparison_cover_produces_the_same_uniform_filled_maximal_limit_with_all_its_native_jet_germs
end
end EMClassification.Tod4
