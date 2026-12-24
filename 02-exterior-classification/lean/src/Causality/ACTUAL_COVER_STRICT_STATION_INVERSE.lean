import CAUSAL_ACTUAL_COVER_STRICT_REACH
import CAUSAL_ACTUAL_TIMELIKE_STATION_CONFINEMENT_R2

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Lift one genuine confined causal piece by the continuous inverse of
the chosen sheet. Its written path and physical cone conditions are
unchanged. The total lift outside the closed parameter interval is
irrelevant; no differentiability of this arbitrary extension is used. -/
theorem actualCoverProjectedTimelikePiece_of_sheetInverse
    (g : MetricField M) (V : (x : M) → TVec x)
    (D U : Set M) (p : Y → D) (q : U → Y) (hq : Continuous q)
    (hinv : ∀ x : U, (p (q x)).val = x.val) {a b : U}
    (h : ∃ c : ℝ → M, c 0 = a.val ∧ c 1 = b.val ∧ MapsTo c (Icc (0 : ℝ) 1) U ∧
      ContinuousOn c (Icc (0 : ℝ) 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
        MDifferentiableAt RModel STModel c t ∧ FutureTimelike g V (c t) (velocity c t)) :
    ActualCoverProjectedTimelikePiece g V D p (q a) (q b) := by
  classical
  obtain ⟨c,h0,h1,hm,hc,hv⟩ := h
  let I := Icc (0 : ℝ) 1
  let j : I → U := fun t => ⟨c t.val,hm t.property⟩
  let d (t : ℝ) := if ht : t ∈ I then q (j ⟨t,ht⟩) else q a
  have hj : Continuous j :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk (fun t => hm t.property)
  have hdread (t : I) : d t.val = q (j t) := by
    simp only [d,dite_eq_left,t.property]
  have hd : ContinuousOn d I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : I.domRestrict d = q ∘ j := funext hdread
    rw [he]
    exact hq.comp hj
  have ht0 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have ha : j ⟨0,ht0⟩ = a := Subtype.ext h0
  have hb : j ⟨1,ht1⟩ = b := Subtype.ext h1
  refine ⟨c,d,(hdread ⟨0,ht0⟩).trans (congrArg q ha),
    (hdread ⟨1,ht1⟩).trans (congrArg q hb),hd,?_,hc,hv⟩
  intro t ht
  exact (hinv (j ⟨t,ht⟩)).symm.trans
    (congrArg (fun y => (p y).val) (hdread ⟨t,ht⟩).symm)


/-- Replace a true projected chronological leg inside one chosen genuine
station and lift each of its unchanged strict pieces through the same
sheet inverse. This is the strict, not weak, readback. -/
theorem actualCoverProjectedChronological_of_stationInverse
    (g : MetricField M) (V : (x : M) → TVec x) (A : Set M)
    (D : Set M) (p : Y → D)
    (N : Set ↑(chronoPast g V A ∩ chronoFuture g V A))
    (hN : IsCausallyConvexIn g V (chronoPast g V A ∩ chronoFuture g V A) N)
    (q : (Subtype.val '' N : Set M) → Y) (hq : Continuous q)
    (hinv : ∀ x : (Subtype.val '' N : Set M), (p (q x)).val = x.val)
    {a b : ↑(chronoPast g V A ∩ chronoFuture g V A)} (ha : a ∈ N) (hb : b ∈ N)
    (h : Chronological g V a.val b.val) :
    ActualCoverProjectedChronological g V D p
      (q ⟨a.val,⟨a,ha,rfl⟩⟩) (q ⟨b.val,⟨b,hb,rfl⟩⟩) := by
  have hsingle {y z : ↑(chronoPast g V A ∩ chronoFuture g V A)}
      (hy : y ∈ N) (hz : z ∈ N) (hp : TimelikePiece g V y.val z.val) :
      ActualCoverProjectedTimelikePiece g V D p
        (q ⟨y.val,⟨y,hy,rfl⟩⟩) (q ⟨z.val,⟨z,hz,rfl⟩⟩) := by
    obtain ⟨c,h0,h1,hc,hv⟩ := hp
    have hm := actualTimelikeWrittenPiece_mapsTo_station g V A N hN hy hz c h0 h1 hc hv
    exact actualCoverProjectedTimelikePiece_of_sheetInverse g V D _ p q hq hinv
      ⟨c,h0,h1,hm,hc,hv⟩
  have go (z : M) (hz : Chronological g V a.val z) :
      ∀ (hzD : z ∈ chronoPast g V A ∩ chronoFuture g V A)
        (hzN : (⟨z,hzD⟩ : ↑(chronoPast g V A ∩ chronoFuture g V A)) ∈ N),
        ActualCoverProjectedChronological g V D p
          (q ⟨a.val,⟨a,ha,rfl⟩⟩) (q ⟨z,⟨⟨z,hzD⟩,hzN,rfl⟩⟩) := by
    change Relation.TransGen (TimelikePiece g V) a.val z at hz
    induction hz with
    | single hp =>
      intro hzD hzN
      exact Relation.TransGen.single (hsingle ha hzN hp)
    | @tail y z hAy hyz ih =>
      intro hzD hzN
      have hR : Chronological g V y z := Relation.TransGen.single hyz
      have hyD := chronoPastFuture_mem_of_between g V A a.property hzD hAy hR
      have hyN := hN a ha ⟨z,hzD⟩ hzN ⟨y,hyD⟩
        (chronological_to_relative_actual g V A hAy a.property hyD)
        (chronological_to_relative_actual g V A hR hyD hzD)
      exact (ih hyD hyN).tail (hsingle hyN hzN hyz)
  exact go b.val h b.property hb

end EMClassification

#print axioms EMClassification.actualCoverProjectedTimelikePiece_of_sheetInverse
#print axioms EMClassification.actualCoverProjectedChronological_of_stationInverse
