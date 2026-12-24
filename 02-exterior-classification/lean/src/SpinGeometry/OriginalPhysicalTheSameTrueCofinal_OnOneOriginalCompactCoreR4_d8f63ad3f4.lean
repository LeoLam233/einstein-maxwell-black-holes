import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve

/-! The fixed compact part of the original quotient can receive the
measured graph rooms from different late genuine fillings. Their
physical metric, four-dimensional immersion, unit normal and
reference clock are unchanged. The maximum uses only the two
original scalar functions restricted to the same compact piece. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false

/-- Changing the name of the orbit point through its literal retained
open page does not change any physical field in the weighted room.
The graph and observer scalars must be the same on that page. -/
theorem c30rTod2_the_literal_retained_orbit_page_transports_the_same_weighted_chart_leaving_its_ambient_metric_four_writer_and_unit_normal_unchanged
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (e : OpenPartialHomeomorph Y X) (p : Y) (U : Set Y) (Uo : IsOpen U) (P : p∈U)
    (src : U⊆e.source) {σ v : Y→ℝ} {sigX V : X→ℝ} {a b C L : ℝ}
    (hs : EqOn (sigX∘e) σ U) (hv : EqOn (V∘e) v U)
    (R : C30RLead14OriginalWeightChart σ v p a b C L) :
    ∃ J : C30RLead14OriginalWeightChart sigX V (e p) a b C L,
      J.chart=(e:Y→X)∘R.chart ∧ J.G=R.G ∧ J.j=R.j ∧ J.n=R.n ∧ J.σ=R.σ := by
  let T := R.U∩R.chart ⁻¹' U
  have Pu : R.chart R.x∈U := R.atPoint.symm ▸ P
  have Ux : R.chart ⁻¹' U∈𝓝 R.x := R.continuous (Uo.mem_nhds Pu)
  have ng : T∈𝓝 R.x := Filter.inter_mem (R.Uo.mem_nhds R.xU) Ux
  obtain ⟨W,Wsub,Wo,Wx⟩ := mem_nhds_iff.mp ng
  have sub : W⊆R.U := fun y Y=>(Wsub Y).1
  have ec : ContinuousAt (e:Y→X) (R.chart R.x) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (src Pu))
  refine ⟨{
    U := W
    Uo := Wo
    x := R.x
    xU := Wx
    chart := (e:Y→X)∘R.chart
    atPoint := congrArg (e:Y→X) R.atPoint
    continuous := ec.comp R.continuous
    G := R.G
    σ := R.σ
    j := R.j
    n := R.n
    W := R.W
    Wo := R.Wo
    jW := fun y Y=>R.jW (sub Y)
    smoothG := R.smoothG
    smoothBil := R.smoothBil
    nondet := R.nondet
    smoothClock := R.smoothClock
    isTemporal := R.isTemporal
    jSmooth := R.jSmooth.mono sub
    nSmooth := R.nSmooth.mono sub
    hPositive := R.hPositive
    hNondet := fun y Y=>R.hNondet y (sub Y)
    metricNear := R.metricNear
    geom := fun y Y=>R.geom y (sub Y)
    frame := R.frame
    lorentz := R.lorentz
    symm := R.symm
    future := R.future
    reserve := R.reserve
    clock := fun y Y=>(hs (Wsub Y).2).trans (R.clock (sub Y))
    angle := fun y Y=>(hv (Wsub Y).2).trans (R.angle (sub Y))
    },rfl,rfl,rfl,rfl,rfl⟩

private theorem c30rTod2_the_positive_clock_on_the_fixed_true_compact_piece_needs_no_extension_of_the_same_height_outside_it
    {X : Type*} [TopologicalSpace X] (K : Set X) (Kc : IsCompact K)
    (σ v : X→ℝ) (sc : ContinuousOn σ K) (vc : ContinuousOn v K)
    (a b C L B β rim : ℝ) (a₀ : 0≤a) (b₀ : 0≤b) (C₀ : 0≤C) (L₀ : 0<L)
    (β₈ : 8≤β) (rim1 : 1≤rim)
    (price : c30rLead14OriginalWeightedConstant a b C L*(B^2+B)<(3/32)*β*(L^((1/2):ℝ))^2)
    (H : ∀ x∈K,σ x∈Icc 1 B) (V : ∀ x,1≤v x)
    (edge : ∀ x∈K\interior K,v x≤rim)
    (room : ∀ x∈interior K,Nonempty (C30RLead14OriginalWeightChart σ v x a b C L)) :
    ∀ y∈K,v y≤Real.exp (Real.log (max 2 rim)+β*Real.log B) := by
  intro y hy
  let a' := L^((1/2):ℝ)
  let C' := c30rLead14OriginalWeightedConstant a b C L
  have a'₀ : 0<a' := Real.rpow_pos_of_pos L₀ _
  have C'₀ : 0≤C' := c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a₀ b₀ C₀ L₀
  have βp : 0≤β := (by norm_num : (0:ℝ)≤8).trans β₈
  let f (q : X) := Real.log (v q)+β*Real.log (σ q)
  have fC : ContinuousOn f K :=
    (vc.log (fun x _=>(zero_lt_one.trans_le (V x)).ne')).add
      (continuousOn_const.mul (sc.log (fun x X=>(zero_lt_one.trans_le (H x X).1).ne')))
  obtain ⟨x,X,hm⟩ := Kc.exists_isMaxOn ⟨y,hy⟩ fC
  have vx : v x≤max 2 rim := by
    by_cases J : x∈interior K
    · have sx : 0<σ x := zero_lt_one.trans_le (H x X).1
      obtain ⟨P⟩ := c30rTod5_one_actual_normal_chart_pays_the_positive_retained_weight_lines
        σ v x a b C L V sx (Classical.choice (room x J))
      have lm (i : Ix3) :
          IsLocalMax (fun t=>((Real.log∘v)∘P.q i) t+β*Real.log ((σ∘P.q i) t)) 0 := by
        have h := P.line i
        have j : P.q i 0∈interior K := h.1.symm ▸ J
        filter_upwards [h.2.1.tendsto.eventually (isOpen_interior.mem_nhds j)] with t ht
        have mt := hm (interior_subset ht)
        change f (P.q i t)≤f x at mt
        simpa only [f,Function.comp_apply,h.1] using mt
      have h :=
        actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
          (fun i=>(Real.log∘v)∘P.q i) (fun i=>σ∘P.q i) P.U P.openU P.zeroU
          (fun i=>(P.line i).2.2.2) (fun i=>(P.line i).2.2.1)
          (fun i t tU=>P.positive i t tU) β (σ x) P.a a' B C' (v x) β₈ sx
          (H x X).2 a'₀ P.low C'₀ price (fun i=>by change σ (P.q i 0)=σ x; rw [(P.line i).1])
          lm P.grad P.lap P.logLap
      exact h.trans (le_max_left _ _)
    · exact (edge x ⟨X,J⟩).trans (le_max_right _ _)
  have xy : Real.log (v y)≤f y :=
    le_add_of_nonneg_right (mul_nonneg βp (Real.log_nonneg (H y hy).1))
  have Xp : 0<σ x := zero_lt_one.trans_le (H x X).1
  have top : f x≤Real.log (max 2 rim)+β*Real.log B :=
    add_le_add (Real.log_le_log (zero_lt_one.trans_le (V x)) vx)
      (mul_le_mul_of_nonneg_left (Real.log_le_log Xp (H x X).2) βp)
  exact (Real.exp_log (zero_lt_one.trans_le (V y))) ▸
    (Real.exp_le_exp.mpr (xy.trans ((hm hy).trans top)))

/-- The same original compact true piece has a common interior
angle bound even when each late graph is solved on a different
filled manifold. No global extension of those graphs' heights
or of their measured angles to the rest of the original orbit
space is assumed. -/
theorem c30rTod2_actual_later_filled_pages_bound_all_original_core_angles_with_one_shared_native_weight_price
    {X : Type*} [TopologicalSpace X] (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)]
    (e : ∀ n,OpenPartialHomeomorph (Y n) X)
    (K : Set X) (Kc : IsCompact K)
    (σ v : ℕ→X→ℝ) (sh sv : ∀ n,Y n→ℝ)
    (sc : ∀ n,ContinuousOn (σ n) K) (vc : ∀ n,ContinuousOn (v n) K)
    (readSig : ∀ n,EqOn (σ n∘e n) (sh n) (e n).source)
    (readV : ∀ n,EqOn (v n∘e n) (sv n) (e n).source)
    (a b C L B β rim : ℝ) (a₀ : 0≤a) (b₀ : 0≤b) (C₀ : 0≤C) (L₀ : 0<L)
    (β₈ : 8≤β) (rim1 : 1≤rim)
    (price : c30rLead14OriginalWeightedConstant a b C L*(B^2+B)<(3/32)*β*(L^((1/2):ℝ))^2)
    (Hs : ∀ n x,x∈K→σ n x∈Icc 1 B) (Hv : ∀ n x,x∈K→1≤v n x)
    (edge : ∀ n x,x∈K\interior K→v n x≤rim)
    (rooms : ∀ n x,x∈interior K→∃ p∈(e n).source,e n p=x ∧
      Nonempty (C30RLead14OriginalWeightChart (sh n) (sv n) p a b C L)) :
    ∀ n x,x∈K→v n x∈Icc 1 (Real.exp (Real.log (max 2 rim)+β*Real.log B)) := by
  intro n x hx
  let V := fun q=>max 1 (v n q)
  have o : Continuous (fun z : ℝ=>max 1 z) := continuous_const.max continuous_id
  have cv : ContinuousOn V K := o.comp_continuousOn (vc n)
  have E (y : X) (Y : y∈K) : V y=v n y := max_eq_right (Hv n y Y)
  have w (y : X) (Y : y∈interior K) :
      Nonempty (C30RLead14OriginalWeightChart (σ n) V y a b C L) := by
    obtain ⟨p,ps,py,⟨P⟩⟩ := rooms n y Y
    let U := (e n).source∩(e n) ⁻¹' interior K
    have Uo : IsOpen U :=
      (e n).continuousOn.isOpen_inter_preimage (e n).open_source isOpen_interior
    have pU : p∈U := by
      refine ⟨ps,?_⟩
      change e n p∈interior K
      rw [py]
      exact Y
    have sv' : EqOn (V∘e n) (sv n) U := by
      intro q Q
      exact (E (e n q) (interior_subset Q.2)).trans (readV n Q.1)
    obtain ⟨J,_,_,_,_,_⟩ :=
      c30rTod2_the_literal_retained_orbit_page_transports_the_same_weighted_chart_leaving_its_ambient_metric_four_writer_and_unit_normal_unchanged
        (e n) p U Uo pU inter_subset_left ((readSig n).mono inter_subset_left) sv' P
    exact ⟨py ▸ J⟩
  refine ⟨Hv n x hx,?_⟩
  rw [←E x hx]
  exact c30rTod2_the_positive_clock_on_the_fixed_true_compact_piece_needs_no_extension_of_the_same_height_outside_it
    K Kc (σ n) V (sc n) cv a b C L B β rim a₀ b₀ C₀ L₀ β₈ rim1 price (Hs n)
    (fun _=>le_max_left _ _) (fun y Y=>(E y Y.1).trans_le (edge n y Y)) w x hx

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_literal_retained_orbit_page_transports_the_same_weighted_chart_leaving_its_ambient_metric_four_writer_and_unit_normal_unchanged
#print axioms EMClassification.Tod4.c30rTod2_actual_later_filled_pages_bound_all_original_core_angles_with_one_shared_native_weight_price
