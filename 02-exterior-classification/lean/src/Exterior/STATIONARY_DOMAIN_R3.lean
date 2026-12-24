import DOC_STATIONARY_CLOCK_R2

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Transport the genuine `TimelikePiece` through the derivative of the same
map. When invoked for a stationary isometry the checked sign must be the
actual orientation sign, not a separate preservation of the reference field. -/
theorem timelikePiece_actual_map (g : MetricField M) (V : (x : M) → TVec x)
    (ψ : M → M) (hψc : Continuous ψ) (hψd : ∀ x, MDifferentiableAt STModel STModel ψ x)
    (hfuture : ∀ x w, FutureTimelike g V x w →
      FutureTimelike g V (ψ x) (mfderiv STModel STModel ψ x w))
    {p q : M} (hpq : TimelikePiece g V p q) : TimelikePiece g V (ψ p) (ψ q) := by
  obtain ⟨c,h0,h1,hcont,hvel⟩ := hpq
  refine ⟨ψ ∘ c, by simp [h0], by simp [h1],
    hψc.continuousOn.comp hcont (Set.mapsTo_univ _ _), ?_⟩
  intro t ht
  obtain ⟨hd,hf⟩ := hvel t ht
  refine ⟨(hψd (c t)).comp t hd, ?_⟩
  have hv : velocity (ψ ∘ c) t = mfderiv STModel STModel ψ (c t) (velocity c t) := by
    unfold velocity
    exact congrArg (fun L : TangentSpace RModel t →L[ℝ] TVec (ψ (c t)) =>
      L (show TangentSpace RModel t from (1 : ℝ))) (mfderiv_comp t (hψd (c t)) hd)
  rw [hv]
  exact hfuture (c t) _ hf

theorem chronological_actual_map (g : MetricField M) (V : (x : M) → TVec x)
    (ψ : M → M) (hψc : Continuous ψ) (hψd : ∀ x, MDifferentiableAt STModel STModel ψ x)
    (hfuture : ∀ x w, FutureTimelike g V x w →
      FutureTimelike g V (ψ x) (mfderiv STModel STModel ψ x w))
    {p q : M} (hpq : Chronological g V p q) : Chronological g V (ψ p) (ψ q) := by
  change Relation.TransGen (TimelikePiece g V) p q at hpq
  induction hpq with
  | single h => exact Relation.TransGen.single (timelikePiece_actual_map g V ψ hψc hψd hfuture h)
  | tail _ h ih => exact Relation.TransGen.tail ih (timelikePiece_actual_map g V ψ hψc hψd hfuture h)

end EMClassification

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] in
theorem stationaryPreservesTrueSaturation (φ : StationaryFlow M) (E : Set M) (t : ℝ) :
    Set.MapsTo (φ.eval t) (saturation φ E) (saturation φ E) := by
  intro x hx
  obtain ⟨s,p,hp,heq⟩ := hx
  exact ⟨t+s,p,hp,(φ.add t s p).trans (congrArg (φ.eval t) heq)⟩

/-- Actual group translates preserve the same exterior once their true
future-timelike action is paid. `E` here is the original selected far tail;
the saturation in the answer is literally the original one. -/
theorem stationaryPreservesActualDOC (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (E : Set M)
    (preserves : ∀ t ⦃p q⦄, Chronological g V p q → Chronological g V (φ.eval t p) (φ.eval t q))
    (t : ℝ) : Set.MapsTo (φ.eval t) (DOC g V φ E) (DOC g V φ E) := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := hp.1
  obtain ⟨z,hz,hzp⟩ := hp.2
  exact ⟨⟨φ.eval t q,stationaryPreservesTrueSaturation φ E t hq,preserves t hpq⟩,
    ⟨φ.eval t z,stationaryPreservesTrueSaturation φ E t hz,preserves t hzp⟩⟩

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] in
/-- With a bounded true return-time set there is no nontrivial stabilizer.
The natural multiples are constructed using the actual complete flow. -/
theorem stationaryFree_of_bounded_returns (φ : StationaryFlow M) (p : M)
    (B : ℝ) (bound : ∀ s, φ.eval s p = p → |s| ≤ B) :
    ∀ t, φ.eval t p = p → t = 0 := by
  intro t ht
  by_contra hne
  have hn : ∀ n : ℕ, φ.eval ((n : ℝ)*t) p = p := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using φ.zero p
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, φ.add, ht]
      exact ih
  have htpos : 0 < |t| := abs_pos.mpr hne
  obtain ⟨n,hbig⟩ := exists_nat_gt (B/|t|)
  have hup := bound ((n : ℝ)*t) (hn n)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hup
  exact (not_lt_of_ge hup) ((div_lt_iff₀ htpos).mp hbig)

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Both chronological witnesses for the actual chosen end line are entries
of the same original stationary saturation. No ambient exterior identity is
assumed for that line. -/
def ClassificationInput.actualDOCLine (H : ClassificationInput (M:=M) (S:=S))
    (x : M) (hx : x ∈ endTail H.selectedEnd.ι H.R)
    (hT : ∀ t, FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)))
    (t : ℝ) : H.outside := by
  refine ⟨H.flow.eval t x, ?_⟩
  change H.flow.eval t x ∈ DOC H.g H.timeDirection H.flow (endTail H.selectedEnd.ι H.R)
  constructor
  · refine ⟨H.flow.eval (t+1) x, ⟨t+1, x, hx,rfl⟩, ?_⟩
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator x hT
      (lt_add_of_pos_right t zero_lt_one)
  · refine ⟨H.flow.eval (t-1) x, ⟨t-1, x, hx,rfl⟩, ?_⟩
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator x hT
      (sub_lt_self t zero_lt_one)

theorem ClassificationInput.actualDOCLine_add (H : ClassificationInput (M:=M) (S:=S))
    (x : M) (hx : x ∈ endTail H.selectedEnd.ι H.R)
    (hT : ∀ t, FutureTimelike H.g H.timeDirection (H.flow.eval t x) (H.T (H.flow.eval t x)))
    (a b : ℝ) : H.flow.eval a (H.actualDOCLine x hx hT b).val = (H.actualDOCLine x hx hT (a+b)).val :=
  (H.flow.add a b x).symm

end EMClassification

#print axioms EMClassification.timelikePiece_actual_map
#print axioms EMClassification.chronological_actual_map
#print axioms EMClassification.stationaryPreservesTrueSaturation
#print axioms EMClassification.stationaryPreservesActualDOC
#print axioms EMClassification.stationaryFree_of_bounded_returns
#print axioms EMClassification.ClassificationInput.actualDOCLine
#print axioms EMClassification.ClassificationInput.actualDOCLine_add
