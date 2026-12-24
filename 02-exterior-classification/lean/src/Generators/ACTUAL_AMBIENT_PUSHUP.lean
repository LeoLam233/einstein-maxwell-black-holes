import CAUSAL_ACTUAL_INTERVAL_LOCAL_TO_GLOBAL
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set
open scoped Manifold
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem actual_ambient_piece_absorbs_strict
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (p : M) → TVec p) (hV : ContinuousDirection V)
    (ht : ∀ p, g p (V p) (V p) < 0)
    {p q : M} (h : CausalPiece g V p q) :
    AbsorbsStrict (Chronological g V) p q := by
  obtain ⟨c,h0,h1,hc,hv⟩ := h
  choose N hN hNm hpert using actual_local_pushup g hg hL V hV ht
  rw [← h0,← h1]
  apply actual_interval_local_to_global (AbsorbsStrict (Chronological g V))
    (AbsorbsStrict.refl _) (fun _ _ _ u v => u.trans v) N hN hNm c hc
  intro x i j hi hj hij hm
  have hsub : Icc i j ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hi hj
  have hsub' : Ioo i j ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hi hj
  obtain ⟨ha,hb⟩ := hpert x c i j hij hm (hc.mono hsub) (fun t ht' => hv t (hsub' ht'))
  constructor
  · intro z hz
    obtain ⟨y,hy,hyj⟩ := ha _ (chronologyActualPoint_futureOpen g hg hL V hV ht z) hz
    exact Relation.TransGen.trans hy hyj
  · intro z hz
    obtain ⟨y,hy,hiy⟩ := hb _ (chronologyActualPoint_pastOpen g hg hL V hV ht z) hz
    exact Relation.TransGen.trans hiy hy

theorem actual_ambient_causal_absorbs_strict
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (p : M) → TVec p) (hV : ContinuousDirection V)
    (ht : ∀ p, g p (V p) (V p) < 0)
    {p q : M} (h : CausalReach g V p q) :
    AbsorbsStrict (Chronological g V) p q := by
  induction h with
  | refl => exact AbsorbsStrict.refl _ _
  | tail _ h' ih => exact ih.trans (actual_ambient_piece_absorbs_strict g hg hL V hV ht h')
end EMClassification
#print axioms EMClassification.actual_ambient_piece_absorbs_strict
#print axioms EMClassification.actual_ambient_causal_absorbs_strict