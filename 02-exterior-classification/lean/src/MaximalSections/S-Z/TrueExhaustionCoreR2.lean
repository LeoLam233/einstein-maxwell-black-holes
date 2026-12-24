import C30RTod5WholePhysicalTruncationR3
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Lattice.Fold

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- Whole-orbit-space compact sets eventually lie inside the
actual unchanged open pastes, for each end's own cutoff scale.
This is valid at the *start* of the switch, not just its rim. -/
theorem c30rTod5_true_individual_radial_thresholds_exhaust_all_original_compacts_in_open_rooms
    {Q I : Type*} [TopologicalSpace Q] [Finite I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (b : I→ℝ) (cl : ∀ i,IsClosed {x:Q|x∈(e i).source∧b i≤(e i x).1})
    (c : ℕ→I→ℝ) (bc : ∀ n i,b i≤c n i) (cInf : ∀ i,Tendsto (fun n=>c n i) atTop atTop) :
    let K (n : ℕ) := (⋃ i,{x:Q|x∈(e i).source∧c n i<(e i x).1})ᶜ
    let W (n : ℕ) := (⋃ i,{x:Q|x∈(e i).source∧c n i≤(e i x).1})ᶜ
    (∀ n,IsOpen (W n) ∧ (W n)⊆K n) ∧
    (∀ C : Set Q,IsCompact C→∀ᶠ n in atTop,C⊆W n) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  intro K W
  let B (i : I) : Set Q := {x:Q|x∈(e i).source∧b i≤(e i x).1}
  let D (n : ℕ) (i : I) : Set Q := {x:Q|x∈(e i).source∧c n i≤(e i x).1}
  have Dc (n : ℕ) (i : I) : IsClosed (D n i) := by
    have O : IsOpen (D n i)ᶜ := by
      apply isOpen_iff_mem_nhds.mpr
      intro x X
      by_cases X' : x∈B i
      · have S : x∈(e i).source := X'.1
        have H : (e i x).1<c n i := lt_of_not_ge (fun L=>X ⟨S,L⟩)
        have T := ((e i).continuousOn.fst.continuousAt ((e i).open_source.mem_nhds S)).tendsto
        exact (T.eventually_lt_const H).mono (fun _ L P=>not_lt_of_ge P.2 L)
      · exact ((cl i).isOpen_compl.eventually_mem X').mono
          (fun _ L P=>L ⟨P.1,(bc n i).trans P.2⟩)
    simpa only [compl_compl] using O.isClosed_compl
  have openW (n : ℕ) : IsOpen (W n) := (isClosed_iUnion_of_finite (Dc n)).isOpen_compl
  have Wsub (n : ℕ) : W n⊆K n := by
    intro x X Y
    obtain ⟨i,S,L⟩ := mem_iUnion.mp Y
    exact X (mem_iUnion.mpr ⟨i,S,L.le⟩)
  refine ⟨fun n=>⟨openW n,Wsub n⟩,?_⟩
  intro C Cc
  have up (i : I) : ∃ a : ℝ,∀ x∈C∩B i,(e i x).1≤a := by
    have F : ContinuousOn (fun x=>(e i x).1) (C∩B i) :=
      (e i).continuousOn.fst.mono (fun _ Y=>Y.2.1)
    have J := (Cc.inter_right (cl i)).image_of_continuousOn F
    obtain ⟨a,H⟩ := J.bddAbove
    exact ⟨a,fun x X=>H (mem_image_of_mem _ X)⟩
  choose a aB using up
  have prev (i : I) : ∃ N,∀ n≥N,a i<c n i :=
    eventually_atTop.mp ((cInf i).eventually (eventually_gt_atTop (a i)))
  choose N hN using prev
  let M := Finset.univ.sup N
  apply eventually_atTop.mpr
  refine ⟨M,?_⟩
  intro n hn x X H
  obtain ⟨i,S,L⟩ := mem_iUnion.mp H
  have bin : x∈B i := ⟨S,(bc n i).trans L⟩
  have Nn : N i≤n := (Finset.le_sup (s:=Finset.univ) (f:=N) (Finset.mem_univ i)).trans hn
  exact not_lt_of_ge (L.trans (aB i x ⟨X,bin⟩)) (hN i n Nn)

/-- Each genuine double solution has an exact original positive
graph on every eventually unchanged open original neighborhood.
The fallback outside the old cut is never read by local limits. -/
theorem c30rTod5_the_original_positive_graph_of_every_filling_is_exact_on_all_fixed_compacts_eventually
    {Q : Type*} [TopologicalSpace Q] (K W : ℕ→Set Q)
    (Wsub : ∀ n,W n⊆K n) (openW : ∀ n,IsOpen (W n))
    (ex : ∀ C : Set Q,IsCompact C→∀ᶠ n in atTop,C⊆W n)
    (d : ∀ n,K n→ℝ) (u : ∀ n,ActualFillingDouble (d n)→ℝ) :
    ∃ U : ℕ→Q→ℝ,∀ C : Set Q,IsCompact C→∀ᶠ n in atTop,∀ x∈C,
      x∈W n ∧ ∀ᶠ y in 𝓝 x,∃ Y : y∈K n,
        U n y=u n (actualFillingDoubleIncl (d n) true ⟨y,Y⟩) := by
  classical
  let U (n : ℕ) (y : Q) : ℝ :=
    if Y : y∈K n then u n (actualFillingDoubleIncl (d n) true ⟨y,Y⟩) else 0
  refine ⟨U,?_⟩
  intro C Cc
  filter_upwards [ex C Cc] with n N
  intro x X
  refine ⟨N X,((openW n).eventually_mem (N X)).mono ?_⟩
  intro y Y
  exact ⟨Wsub n Y,dite_eq_left (Wsub n Y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_true_individual_radial_thresholds_exhaust_all_original_compacts_in_open_rooms
#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_graph_of_every_filling_is_exact_on_all_fixed_compacts_eventually
