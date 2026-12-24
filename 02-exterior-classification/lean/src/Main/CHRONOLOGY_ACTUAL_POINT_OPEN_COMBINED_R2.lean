import CHRONOLOGY_ACTUAL_TILTED_DATA_R2
import CAUSAL_POSITIVE_AFFINE_PIECE_R3

/- Original checked-digest draft block: CHRONOLOGY_ACTUAL_ONE_PIECE_FUTURE_OPEN -/
open Set Filter
open scoped Manifold Topology

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Local extension of a genuine timelike piece: a neighborhood of its
actual final event is in the original chronological future of its start.
The piece is only assumed to be differentiable in its interior. -/
theorem chronologyActualOnePiece_futureNeighborhood
    (g : MetricField M) (hs : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0)
    {p q : M} (h : TimelikePiece g V p q) :
    {y | Chronological g V p y} ∈ 𝓝 q := by
  obtain ⟨c,h0,h1,hcont,hder⟩ := h
  subst p
  subst q
  let p := c 1
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,η,hη,r,hr,C,hP,he,hclose,hcoeff⟩ :=
    chronologyActualCenter_openingData g hs hL V hVc hV p
  let P := Metric.closedBall (0:SpaceTimeModel) r
  let B := chronologyActualFrameMetric g p L z₀
  let v := chronologyActualFrameDirection V p L z₀
  let E := chronologyFixedTimeVector η
  let τ := chronologyFixedTimeForm η
  let F := chronologyActualFrameEncode p L z₀
  let O := (fun z : SpaceTimeModel => z₀+L.symm z) ⁻¹' e.target
  have hO : IsOpen O :=
    (isOpen_extChartAt_target p).preimage (continuous_const.add L.symm.continuous)
  have hOmap : ∀ z ∈ O, z₀+L.symm z ∈ e.target := fun _ h => h
  have hO₀ : 0 ∈ O := by
    change z₀+L.symm 0 ∈ e.target
    rw [map_zero,add_zero]
    exact mem_extChartAt_target p
  have hV' : ContinuousOn v O := chronologyFixedFrame_actualDirection_continuous V hVc p L z₀
  have hB (i j : Fin 4) : ContinuousOn
      (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) O :=
    (chronologyFixedFrame_actualCoefficients_smooth g hs p L z₀ _ _).continuousOn
  have h0P : (0:SpaceTimeModel) ∈ P := Metric.mem_closedBall_self hr.le
  have hE : ‖E‖ = 1 := chronologyFixedTime_norm_eq η hη
  obtain ⟨R,hR,hFinal⟩ := chronologyActualFinalChordBuffer g V p L z₀ O hO hO₀
    hOmap E hE hV' hB (he 0 h0P)
  let z := fun t => F (c t)
  let w := fun t => L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (velocity c t))
  obtain ⟨a₀,ha₀,hz,hbox,hz₁,hleg⟩ :=
    chronologyActualWrittenTailData g V c hcont hder L (r/2) (by linarith)
  let a := (a₀+1)/2
  have ha₀a : a₀ < a := by dsimp [a]; linarith [ha₀.2]
  have ha₁ : a < 1 := by dsimp [a]; linarith [ha₀.2]
  have ha : a ∈ Ioo a₀ 1 := ⟨ha₀a,ha₁⟩
  have hbox' (t : ℝ) (ht : t ∈ Icc a₀ 1) : z t ∈ P := by
    change dist (z t) 0 ≤ r
    rw [dist_zero_right]
    linarith [(hbox t ht).2]
  have hzO (t : ℝ) (ht : t ∈ Icc a₀ 1) : z t ∈ O := hP (z t) (hbox' t ht)
  obtain ⟨t,ht,ρ,hρ,hStart⟩ := chronologyActualStartChordBuffer g V p L z₀ O hO hOmap
    z a a₀ ha₀a (w a) (hleg a ha).1 hV' hB (hzO a (Ioo_subset_Icc_self ha)) (hleg a ha).2
  have hto (s : ℝ) (hp : s ∈ Ioo a 1) : s ∈ Ioo a₀ 1 :=
    ⟨ha₀a.trans hp.1,hp.2⟩
  have hTime (s : ℝ) (hp : s ∈ Ioo a 1) : 0 < τ (w s) := by
    have h := hbox' s (Ioo_subset_Icc_self (hto s hp))
    exact chronologyActualWrittenTime_positive g hL V hV p L z₀ (z s) (w s) η hη
      (hP (z s) h) (hclose (z s) h) (he (z s) h) (hleg s (hto s hp)).2
  let T := τ ∘ z
  have hz' : ContinuousOn z (Icc a 1) :=
    hz.mono fun s hs => ⟨ha₀a.le.trans hs.1,hs.2⟩
  obtain ⟨hTab,ζ,hζ,haζ,hbζ,hζmap,hzζ,hζder⟩ := chronologyActualNormalizedLeg z w τ
    ha₁ hz' (fun s hs => (hleg s (hto s hs)).1) hTime
  let k := fun s => z (ζ s)
  let W := fun s => (τ (w (ζ s)))⁻¹ • w (ζ s)
  have hk (s : ℝ) (hts : s ∈ Icc (T a) (T 1)) : ‖k s‖ ≤ r/2 :=
    (hbox (ζ s) ⟨ha₀a.le.trans (hζmap hts).1,(hζmap hts).2⟩).2.le
  have hWcone (s : ℝ) (hts : s ∈ Ioo (T a) (T 1)) : B (k s) (W s) (W s) ≤ 0 := by
    have hh := (hζder s hts).1
    exact (chronologyWrittenCone_positiveScale (B (k s)) (v (k s)) (w (ζ s))
      ((τ (w (ζ s)))⁻¹) (inv_pos.mpr (hTime (ζ s) hh)) (hleg (ζ s) (hto (ζ s) hh)).2).1.le
  let ε := min ρ (min R (r/2)) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hερ : ε < ρ := by
    have h := min_le_left ρ (min R (r/2))
    dsimp [ε]
    linarith
  have hεR : ε < R := by
    have h := (min_le_right ρ (min R (r/2))).trans (min_le_left R (r/2))
    dsimp [ε]
    linarith
  have hεr : ε ≤ r/2 := by
    have h := (min_le_right ρ (min R (r/2))).trans (min_le_right R (r/2))
    dsimp [ε]
    linarith
  have hΔ : ‖(-ε) • E‖ < ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hε,hE,mul_one]
    exact hερ
  have hts : t ∈ Icc a₀ 1 := ⟨ht.1.le,ht.2.le.trans ha₁.le⟩
  have hPre := timelikePiece_positiveAffineCut g V c (a:=0) (b:=t)
    le_rfl (ha₀.1.trans ht.1) hts.2 hcont hder
  have hStart' := hStart ((-ε) • E) hΔ
  rw [chronologyActualFrame_point_encode p (c t) L z₀ (hbox t hts).1] at hStart'
  let K := 48*(C:ℝ)+1
  let σ := chronologyPastShift ε K (T a)
  let δ := -σ (T 1)
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0 < δ := neg_pos.mpr (chronologyPastShift_neg ε K (T a) (T 1) hε)
  have hδε : δ ≤ ε := by
    have h := chronologyPastShift_abs_le ε K (T a) (T 1) hε.le hK₀ hTab.le
    simpa only [abs_of_neg (chronologyPastShift_neg ε K (T a) (T 1) hε),δ,σ] using h
  have hShift := chronologyActualTerminalShift_leg g hL V hV p L z₀ η r ε
    (T a) (T 1) hη hε hεr hTab C P rfl hP hclose hcoeff he k W hzζ hk
    (fun s h => (hζder s h).2.1) (fun s h => (hζder s h).2.2) hWcone
  have hShift' : TimelikePiece g V (chronologyActualFramePoint p L z₀ (z a+(-ε) • E))
      (chronologyActualFramePoint p L z₀ ((-δ) • E)) := by
    have hstart : k (T a)+σ (T a) • E = z a+(-ε) • E := by
      have hkT : k (T a) = z a := congrArg z (show ζ (T a) = a from haζ)
      rw [hkT]
      simp [σ,chronologyPastShift]
    have hend : k (T 1)+σ (T 1) • E = (-δ) • E := by
      have hkT : k (T 1) = 0 := (congrArg z (show ζ (T 1) = 1 from hbζ)).trans hz₁
      rw [hkT,zero_add]
      simp [δ]
    change TimelikePiece g V (chronologyActualFramePoint p L z₀ (k (T a)+σ (T a) • E))
      (chronologyActualFramePoint p L z₀ (k (T 1)+σ (T 1) • E)) at hShift
    rw [hstart,hend] at hShift
    exact hShift
  obtain ⟨d,hd,hRoute⟩ := hFinal δ ⟨hδ,hδε.trans_lt hεR⟩
  let U := e.source ∩ F ⁻¹' Metric.ball (0:SpaceTimeModel) d
  have hF : ContinuousOn F e.source :=
    L.continuous.comp_continuousOn ((continuousOn_extChartAt p).sub continuous_const.continuousOn)
  have hU : IsOpen U :=
    hF.isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨mem_extChartAt_source p,?_⟩
    change F p ∈ Metric.ball 0 d
    have hp0 : F p=0 := hz₁
    rw [hp0]
    exact Metric.mem_ball_self hd
  refine Filter.mem_of_superset (hU.mem_nhds hpU) ?_
  intro y hy
  have hEnd := hRoute (F y) hy.2
  rw [chronologyActualFrame_point_encode p y L z₀ hy.1] at hEnd
  exact (((Relation.TransGen.single hPre).trans (Relation.TransGen.single hStart')).trans
    (Relation.TransGen.single hShift')).trans (Relation.TransGen.single hEnd)

end EMClassification

/- Original checked-digest draft block: CHRONOLOGY_ACTUAL_POINT_OPEN -/
open Set Filter

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

theorem chronologyActualPoint_futureOpen
    (g : MetricField M) (hs : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    IsOpen {q | Chronological g V p q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change Relation.TransGen (TimelikePiece g V) p q at hq
  induction hq with
  | single h =>
      exact chronologyActualOnePiece_futureNeighborhood g hs hL V hVc hV h
  | tail hp hq _ =>
      have ho := chronologyActualOnePiece_futureNeighborhood g hs hL V hVc hV hq
      exact Filter.mem_of_superset ho (fun _ hx => hp.trans hx)

theorem chronologyActualPoint_pastOpen
    (g : MetricField M) (hs : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) (q : M) :
    IsOpen {p | Chronological g V p q} := by
  have hn (x : M) : g x (-V x) (-V x) < 0 := by
    simpa only [map_neg,neg_apply,neg_neg] using hV x
  have h := chronologyActualPoint_futureOpen g hs hL (fun x => -V x)
    (actualContinuousDirection_neg V hVc) hn q
  have he : {p | Chronological g (fun x => -V x) q p} =
      {p | Chronological g V p q} := by
    exact Set.ext (fun p => actualChronological_reverse_iff g V p q)
  rwa [he] at h

end EMClassification

#print axioms EMClassification.chronologyActualOnePiece_futureNeighborhood
#print axioms EMClassification.chronologyActualPoint_futureOpen
#print axioms EMClassification.chronologyActualPoint_pastOpen
