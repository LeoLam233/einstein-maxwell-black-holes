import TOD4_TOD5_S1_ACTUAL_SHRINKING_SEPARATED_BRIDGES_RETAIN_NONZERO_DURATION_AND_BOTH_LABELS_R2
import TOD4_S1_ACTUAL_SAME_BOUNDED_WIDER_WORDS_GIVE_ORIGINAL_BAND_BRIDGE_R5

open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff BoundedContinuousFunction
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3300000 in
/-- The same limiting original physical causal arc also comes
with its own continuous path in the original separated carrier.
The approximants themselves can move in the smooth thickening
outside the original closed side. Their physical words and
source paths are required to be the same via the thickening map. -/
theorem ClassificationInput.actualS1_same_widened_physical_words_and_separated_source_give_own_label_causal_bridge
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (KC : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    {I : Type*} [Fintype I] (p : I→M) (room : ∀ i,ActualS1OriginalFrozenClockRoom H V (p i))
    (χ : I→M→ℝ) (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i)) (su : ∀ i,tsupport (χ i)⊆(room i).P)
    (cover : ∀ x∈K,∃ i,χ i x=1)
    (E : Topology.IsClosedEmbedding
      (actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘Subtype.val : K→_))
    (R : ℝ) (R0 : 0≤R) (δ : ℕ→ℝ) (δp : ∀ n,0≤δ n) (δ0 : Tendsto δ atTop (𝓝 0))
    (W : ∀ n,ActualS1WidenedFiniteUnitWord H V (δ n) K) (bound : ∀ n,(W n).t (W n).n≤R)
    {X : Type*} [MetricSpace X] (Kx Cx Ax Bx : Set X) (Kxc : IsCompact Kx) (Cxc : IsCompact Cx)
    (Ksub : Kx⊆Cx) (Ac : IsClosed Ax) (Bc : IsClosed Bx) (AB : Disjoint Ax Bx)
    (π : X→M) (πc : Continuous π) (PK : MapsTo π Cx K)
    (two : ∀ y∈π '' Kx,∃ a b : X,∀ z∈Kx,π z=y→z=a∨z=b) :
    let d := fun n=>(W n).t (W n).n
    let d0 : ∀ n,0≤d n := fun n=>by
      change 0≤(W n).t (W n).n
      rw [←(W n).t0]
      exact (W n).mono (Nat.zero_le (W n).n)
    let J := Set.Icc (0:ℝ) R
    ∀ u : ℕ→J→ᵇX,
      (∀ n t,u n t∈Cx) →
      (∀ n t,π (u n t)=(W n).curve (actualS1FiniteArcClockClamp (d n) (d0 n) t.val).val) →
      (∀ O : Set X,IsOpen O→Kx⊆O→∀ᶠ n in atTop,∀ t,u n t∈O) →
      (∀ O : Set X,IsOpen O→Ax⊆O→∀ᶠ n in atTop,u n ⟨0,le_rfl,R0⟩∈O) →
      (∀ O : Set X,IsOpen O→Bx⊆O→∀ᶠ n in atTop,u n ⟨d n,d0 n,bound n⟩∈O) →
      ∃ (b : ℝ→X) (l : ℝ),Continuous b ∧ b 0∈Ax ∧ b l∈Bx ∧
        (∀ t,b t∈Kx) ∧ ActualS1SameOriginalRoughCausalArc H (π '' Kx) (π∘b) l := by
  intro d d0 J u UC read near start finish
  let F := actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
  let a := fun n=>(W n).curve
  let w := fun n s=>a n (actualS1FiniteArcClockClamp (d n) (d0 n) s).val
  have FS (q : M) : ContDiffOn ℝ ∞ (F∘(extChartAt STModel q).symm) (extChartAt STModel q).target := by
    apply contDiffOn_pi.mpr
    intro i
    exact actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
      (p i) q (χ i) (SC i) ((su i).trans (room i).Ps)
  have FC : Continuous F := actualS1_finite_same_physical_observation_continuous_within_support_charts
    χ (fun i=>extChartAt STModel (p i)) (fun i=>(extChartAt STModel (p i)).source)
    (fun i=>(SC i).continuous) (fun i=>continuousOn_extChartAt (p i))
    (fun i=>isOpen_extChartAt_source (p i)) (fun i=>(su i).trans (room i).Ps)
  obtain ⟨L,P⟩ := ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae
    (H:=H) (V:=V) VS K KC KT F FS
  have AL (n : ℕ) : LipschitzWith L (F∘w n) := by
    let g := actualS1FiniteArcClockClamp (d n) (d0 n)
    let h := fun t : Icc (0:ℝ) (d n)=>F (a n t.val)
    have J0 : LipschitzWith L h := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      exact (P _ (W n)).1.dist_le_mul s.val s.property t.val t.property
    have R := J0.comp (actualS1_finite_arc_clock_clamp_lipschitz (d n) (d0 n))
    have E : h ∘ g = F ∘ w n := rfl
    change LipschitzWith (L*1) (h ∘ g) at R
    rwa [mul_one,E] at R
  let Q := F∘π
  have Qc : Continuous Q := FC.comp πc
  have twoQ : ∀ y∈Q '' Kx,∃ a b : X,∀ z∈Kx,Q z=y→z=a∨z=b := by
    rintro y ⟨x,X,rfl⟩
    obtain ⟨a,b,T⟩ := two (π x) ⟨x,X,rfl⟩
    refine ⟨a,b,fun z Z R=>T z Z ?_⟩
    exact congrArg Subtype.val (E.isEmbedding.injective
      (show F (⟨π z,PK (Ksub Z)⟩:K).val=F (⟨π x,PK (Ksub X)⟩:K).val from R))
  have PJ : ∀ e>0,∃ r>0,∀ n s t,dist s t<r→dist (Q (u n s)) (Q (u n t))<e := by
    intro e e0
    let r := e/((L:ℝ)+1)
    have r0 : 0<r := div_pos e0 (by positivity)
    refine ⟨r,r0,fun n s t S=>?_⟩
    have D := (AL n).dist_le_mul s.val t.val
    change dist (F (π (u n s))) (F (π (u n t)))<e
    rw [read n s,read n t]
    have Z := (lt_div_iff₀ (show 0<(L:ℝ)+1 by positivity)).mp S
    have E : (L:ℝ)*dist s t≤dist s t*((L:ℝ)+1) := by
      nlinarith only [dist_nonneg (x:=s) (y:=t)]
    exact D.trans_lt (E.trans_lt Z)
  obtain ⟨v,l,ρ,M,WU,WL,vK,l0,vA,vB⟩ :=
    actualS1_shrinking_widened_bridges_with_bounded_time_retain_both_true_labels
      Kx Cx Ax Bx Kxc Cxc Ac Bc AB Q Qc twoQ R R0 u (fun n=>⟨d n,d0 n,bound n⟩) UC near PJ start finish
  let cl := actualS1FiniteArcClockClamp R R0
  let b := v∘cl
  have bC : Continuous b := v.continuous.comp (actualS1_finite_arc_clock_clamp_lipschitz R R0).continuous
  have Dlim : Tendsto (d∘ρ) atTop (𝓝 l.val) := continuous_subtype_val.continuousAt.tendsto.comp WL
  have Jcl (s : ℝ) (S : s∈J) : cl s=⟨s,S⟩ :=
    actualS1_finite_arc_clock_clamp_same_if_inside R R0 s S
  have conv : ∀ η>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) R,dist (F (w (ρ n) s)) (F (π (b s)))<η := by
    intro η η0
    have Cq := Cxc.uniformContinuousOn_of_continuous Qc.continuousOn
    obtain ⟨e,e0,Hc⟩ := Metric.uniformContinuousOn_iff.mp Cq η η0
    filter_upwards [Metric.tendsto_nhds.mp WU e e0] with n V s S
    let t : J := ⟨s,S⟩
    have le : dist (u (ρ n) t) (v t)≤dist (u (ρ n)) v := by
      simpa only [NNReal.coe_one,one_mul] using
        (BoundedContinuousFunction.lipschitz_eval_const t).dist_le_mul (u (ρ n)) v
    have h := Hc (u (ρ n) t) (UC _ _) (v t) (Ksub (vK t)) (le.trans_lt V)
    change dist (F (π (u (ρ n) t))) (F (π (v t)))<η at h
    rw [read (ρ n) t] at h
    have E : b s=v t := congrArg (fun z : J=>v z) (Jcl s S)
    rw [E]
    exact h
  have lim (s : ℝ) (S : s∈J) : Tendsto (fun n=>F (w (ρ n) s)) atTop (𝓝 (F (π (b s)))) :=
    Metric.tendsto_nhds.mpr (fun e e0=>(conv e e0).mono (fun _ H=>H s S))
  have bL : LipschitzOnWith L (F∘(π∘b)) (Icc 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s S t T
    exact le_of_tendsto ((lim s S).dist (lim t T)) (Eventually.of_forall (fun n=>(AL (ρ n)).dist_le_mul s t))
  have JJ (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (δ n) (a n) s := (P _ (W n)).2
  have Jlim (j : ℝ) (J : j<l.val) := H.actualS1_same_bounded_words_before_limiting_last_time_keep_native_jets
    V d d0 a δ δp JJ ρ l.val j Dlim J
  have aK (n : ℕ) (s : ℝ) : w (ρ n) s∈K :=
    (W (ρ n)).inside (actualS1FiniteArcClockClamp (d (ρ n)) (d0 (ρ n)) s).property
  refine ⟨b,l.val,bC,?_,?_,fun s=>vK (cl s),?_⟩
  · change v (cl 0)∈Ax
    rwa [Jcl 0 ⟨le_rfl,R0⟩]
  · change v (cl l.val)∈Bx
    rwa [show cl l.val=l from Jcl l.val l.property]
  · exact H.actualS1_same_bounded_future_wider_observation_limit_is_original_rough_causal V p room χ SC su
      K (π '' Kx) KC (by rintro _ ⟨y,Y,rfl⟩; exact PK (Ksub Y))
      (fun n=>w (ρ n)) (π∘b) (πc.comp bC) l.val R l0 l.property.2
      (fun s _=>⟨b s,vK (cl s),rfl⟩) (fun _ ⟨y,Y,e⟩=>e ▸ cover _ (PK (Ksub Y)))
      aK L (δ∘ρ) (δ0.comp M.tendsto_atTop) bL
      (Eventually.of_forall (fun n=>(AL (ρ n)).lipschitzOnWith)) conv Jlim

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_widened_physical_words_and_separated_source_give_own_label_causal_bridge
