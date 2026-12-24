import C30RSeatSpin.OriginalPhysicalOneFiniteFamilyOfActualAngularWindowsCoversEveryUnitSlabOfTheSameNormalizedDegenerateEndR4

/-! A compact angular face needs just finitely many genuine buffered room
estimates to control the same physical lapse everywhere in one sufficiently
deep marked tail. The original logarithmic radius is used literally.
The result also transports to any already registered family of deeper
original cuts that is cofinal with this same marked tail. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic
open scoped Topology
noncomputable section
set_option autoImplicit false

local notation "Y" => (ℝ×ℝ)

variable {Q C : Type*} [TopologicalSpace Q] [TopologicalSpace C]
  [ChartedSpace Y C] [CompactSpace C]

theorem the_same_actual_compact_angular_rooms_give_uniform_lapse_decay_on_every_whole_deep_marked_cross_section
    (l : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ)
    (N : Q→ℝ) (O : C→Set Y)
    (openO : ∀i,IsOpen (O i)) (center : ∀i,chartAt Y i i∈O i)
    (localDecay : ∀i (K : Set Y),IsCompact K → K⊆(chartAt Y i).target∩O i →
      ∀ε>0,∀ᶠ s : ℝ in atTop,∀y∈K,|N (l.symm (s,(chartAt Y i).symm y))|<ε) :
    ∀ε>0,∃ d>b,∀q∈l.source,d≤(l q).1→|N q|<ε := by
  classical
  let χ : C→OpenPartialHomeomorph C Y := chartAt Y
  have ini (i : C) : i∈(χ i).source := mem_chart_source _ _
  have target (i : C) :
      ({χ i i}:Set Y)⊆(χ i).target∩O i := by
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact ⟨(χ i).map_source (ini i),center i⟩
  choose A Ak Ai Ao using (fun i : C=>
    exists_compact_between (isCompact_singleton : IsCompact ({χ i i}:Set Y))
      ((χ i).open_target.inter (openO i)) (target i))
  let U : C→Set C := fun i=>(χ i).source∩(χ i) ⁻¹' interior (A i)
  have Uo (i : C) : IsOpen (U i) :=
    (χ i).continuousOn.isOpen_inter_preimage (χ i).open_source isOpen_interior
  have Uc : (univ:Set C)⊆⋃i,U i := by
    intro i _
    exact mem_iUnion.mpr ⟨i,ini i,Ai i (mem_singleton _)⟩
  obtain ⟨P,covers⟩ := isCompact_univ.elim_finite_subcover U Uo Uc
  intro ε ep
  have ready (i : ↥P) : ∀ᶠ s : ℝ in atTop,∀y∈A i.val,|N (l.symm (s,(χ i.val).symm y))|<ε :=
    localDecay i.val (A i.val) (Ak i.val) (Ao i.val) ε ep
  have simultaneous : ∀ᶠ s : ℝ in atTop,∀i : ↥P,∀y∈A i.val,|N (l.symm (s,(χ i.val).symm y))|<ε :=
    Filter.eventually_all.mpr ready
  obtain ⟨d,deep⟩ := eventually_atTop.mp simultaneous
  refine ⟨max b d+1,(le_max_left _ _).trans_lt (lt_add_one _),fun q hq h=>?_⟩
  obtain ⟨i,h₁⟩ := mem_iUnion.mp (covers (mem_univ (l q).2))
  obtain ⟨pi,h₂⟩ := mem_iUnion.mp h₁
  have D : d≤(l q).1 := (le_max_right b d).trans ((le_of_lt (lt_add_one _)).trans h)
  have p := deep (l q).1 D ⟨i,pi⟩ ((χ i) (l q).2) (interior_subset h₂.2)
  rw [(χ i).left_inv h₂.1,Prod.eta,l.left_inv hq] at p
  exact p

theorem the_whole_deep_lapse_limit_on_the_same_marked_log_product_reads_back_on_each_cofinal_original_inner_cut
    (l : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (N : Q→ℝ)
    (inner : ℕ→Set Q)
    (late : ∀D>b,∃n,∀q∈inner n,q∈l.source ∧ D≤(l q).1)
    (small : ∀ε>0,∃ D>b,∀q∈l.source,D≤(l q).1→|N q|<ε) :
    ∀ε>0,∃ n,∀q∈inner n,N q<ε := by
  intro ε ep
  obtain ⟨D,Dp,control⟩ := small ε ep
  obtain ⟨n,inside⟩ := late D Dp
  exact ⟨n,fun q h=>(le_abs_self _).trans_lt (control q (inside q h).1 (inside q h).2)⟩

#print axioms the_same_actual_compact_angular_rooms_give_uniform_lapse_decay_on_every_whole_deep_marked_cross_section
#print axioms the_whole_deep_lapse_limit_on_the_same_marked_log_product_reads_back_on_each_cofinal_original_inner_cut
end
end EMClassification.Tod3.C30RSeatFlux
