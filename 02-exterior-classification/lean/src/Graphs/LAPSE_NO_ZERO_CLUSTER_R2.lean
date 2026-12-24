import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! C30R graph compactness: package zero-lapse clusters by the nested
closures of genuinely late points on the same graphs. The largest
limiting height implements the contradiction with a short stationary
orbit segment. The geometric local extension is a separate input. -/
namespace EMClassification.Tod4
open Filter Set
open scoped Topology
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def graphLateSmallLapse (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (k : ℕ) : Set (B × ℝ) :=
  {z | ∃ n ≥ k, z.2 = u n z.1 ∧ L n z.1 ≤ ε k}

def graphZeroLapseHeights (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (x : B) : Set ℝ :=
  {h | ∀ k : ℕ, (x,h) ∈ closure (graphLateSmallLapse u L ε k)}

theorem graphLateSmallLapse_antitone (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (hε : Antitone ε) :
    Antitone (fun k => closure (graphLateSmallLapse u L ε k)) := by
  intro i j hij
  apply closure_mono
  rintro z ⟨n,hn,hu,hL⟩
  exact ⟨n,hij.trans hn,hu,hL.trans (hε hij)⟩

theorem graphZeroLapseHeights_isClosed (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (x : B) :
    IsClosed (graphZeroLapseHeights u L ε x) := by
  have he : graphZeroLapseHeights u L ε x =
      ⋂ k : ℕ, (fun h : ℝ => (x,h)) ⁻¹' closure (graphLateSmallLapse u L ε k) := by
    ext h
    simp [graphZeroLapseHeights]
  rw [he]
  exact isClosed_iInter fun k => isClosed_closure.preimage (continuous_const.prodMk continuous_id)

theorem graphZeroLapseHeights_maximum_contradiction
    (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (x : B) (a b : ℝ)
    (hBound : graphZeroLapseHeights u L ε x ⊆ Icc a b)
    (hHigher : ∀ h ∈ graphZeroLapseHeights u L ε x,
      ∃ h' ∈ graphZeroLapseHeights u L ε x, h<h') :
    graphZeroLapseHeights u L ε x = ∅ := by
  by_contra hn
  have hne : (graphZeroLapseHeights u L ε x).Nonempty := Set.nonempty_iff_ne_empty.mpr hn
  have hComp : IsCompact (graphZeroLapseHeights u L ε x) :=
    isCompact_Icc.of_isClosed_subset (graphZeroLapseHeights_isClosed u L ε x) hBound
  obtain ⟨h,hh,hMax⟩ := hComp.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨v,hv,hvlt⟩ := hHigher h hh
  exact (not_lt_of_ge (hMax hv)) hvlt

theorem graphLateLapse_uniform_from_no_cluster
    (u L : ℕ → B → ℝ) (ε : ℕ → ℝ) (hε : Antitone ε) (he : ∀ k, 0 < ε k)
    (K : Set B) (hK : IsCompact K) (a b : ℝ) (N : ℕ)
    (hHeight : ∀ n ≥ N, ∀ x ∈ K, u n x ∈ Icc a b)
    (hNo : ∀ x ∈ K, graphZeroLapseHeights u L ε x = ∅) :
    ∃ k ≥ N, 0 < ε k ∧ ∀ n ≥ k, ∀ x ∈ K, ε k < L n x := by
  classical
  let C : Set (B×ℝ) := K ×ˢ Icc a b
  let W : ℕ → Set (B×ℝ) := fun k => (closure (graphLateSmallLapse u L ε k))ᶜ
  have hC : IsCompact C := hK.prod isCompact_Icc
  have hWO (k : ℕ) : IsOpen (W k) := isClosed_closure.isOpen_compl
  have hCover : C ⊆ ⋃ k, W k := by
    intro z hz
    by_contra hn
    have hh : z.2 ∈ graphZeroLapseHeights u L ε z.1 := by
      change ∀ k, (z.1,z.2) ∈ closure (graphLateSmallLapse u L ε k)
      intro k
      by_contra hk
      exact hn (mem_iUnion.mpr ⟨k,hk⟩)
    rw [hNo z.1 hz.1] at hh
    exact hh
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover W hWO hCover
  let k := max N (t.sup id)
  refine ⟨k,le_max_left _ _,he k,?_⟩
  intro n hn x hx
  have hz : (x,u n x) ∈ C := ⟨hx,hHeight n ((le_max_left _ _).trans hn) x hx⟩
  have hU : (x,u n x) ∈ ⋃ j ∈ t, W j := ht hz
  rcases mem_iUnion.mp hU with ⟨j,hj⟩
  rcases mem_iUnion.mp hj with ⟨hjt,hjw⟩
  have hjk : j ≤ k :=
    (show id j ≤ t.sup id from Finset.le_sup hjt).trans (le_max_right _ _)
  by_contra! hL
  have hn' : (x,u n x) ∈ graphLateSmallLapse u L ε k := ⟨n,hn,rfl,hL⟩
  have hh := graphLateSmallLapse_antitone u L ε hε hjk (subset_closure hn')
  exact hjw hh

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphZeroLapseHeights_isClosed
#print axioms EMClassification.Tod4.graphZeroLapseHeights_maximum_contradiction
#print axioms EMClassification.Tod4.graphLateLapse_uniform_from_no_cluster