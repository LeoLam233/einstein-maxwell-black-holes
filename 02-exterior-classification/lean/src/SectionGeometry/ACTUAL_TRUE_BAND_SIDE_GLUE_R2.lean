import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The actual deformed-height band glues sides, not just surfaces.
Where a vertical interval touches an artificial rim the old side is
unchanged, and the same is true on the time annuli. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Topology
noncomputable section

theorem actualS1_same_band_far_from_old_height_preserves_both_signs
    (t s h ρ : ℝ) (ρ0 : 0<ρ) (H : |h-s|<ρ/3)
    (far : 2*ρ/3 < |t-s|) :
    (t<h↔t<s) ∧ (h<t↔s<t) := by
  have H := abs_lt.mp H
  rcases le_total 0 (t-s) with E|E
  · rw [abs_of_nonneg E] at far
    have A : s<t := by linarith
    have B : h<t := by linarith
    exact ⟨iff_of_false (not_lt_of_ge B.le) (not_lt_of_ge A.le),iff_of_true B A⟩
  · rw [abs_of_nonpos E] at far
    have A : t<s := by linarith
    have B : t<h := by linarith
    exact ⟨iff_of_true B A,iff_of_false (not_lt_of_ge B.le) (not_lt_of_ge A.le)⟩

theorem actualS1_actual_artificial_rims_do_not_create_a_graph
    (t l r h : ℝ) (T : t∈Ioo l r) :
    (r<h→t<h ∧ t≠h) ∧ (h<l→h<t ∧ t≠h) := by
  exact ⟨fun R => ⟨T.2.trans R,(T.2.trans R).ne⟩,
    fun L => ⟨L.trans T.1,(L.trans T.1).ne'⟩⟩

def actualS1BandPast {M : Type*} (W U P : Set M) (d : M→ℝ) : Set M :=
  (U ∩ P) ∪ (W ∩ {x | d x<0})

def actualS1BandFuture {M : Type*} (W U F : Set M) (d : M→ℝ) : Set M :=
  (U ∩ F) ∪ (W ∩ {x | 0<d x})

def actualS1BandInterface {M : Type*} (W U P F : Set M) (d : M→ℝ) : Set M :=
  (actualS1BandPast W U P d ∪ actualS1BandFuture W U F d)ᶜ

theorem actualS1_new_side_partition_glues_on_the_actual_open_band
    {M : Type*} [TopologicalSpace M] (W U P F : Set M) (d : M→ℝ)
    (oW : IsOpen W) (oU : IsOpen U) (oP : IsOpen P) (oF : IsOpen F)
    (dC : ContinuousOn d W) (PF : Disjoint P F) (cover : U∪W=univ)
    (pl : ∀ x∈U∩W,d x<0↔x∈P) (fu : ∀ x∈U∩W,0<d x↔x∈F) :
    let P' := actualS1BandPast W U P d
    let F' := actualS1BandFuture W U F d
    let S' := actualS1BandInterface W U P F d
    IsOpen P' ∧ IsOpen F' ∧ IsClosed S' ∧ Disjoint P' F' ∧ P'∪F'∪S'=univ ∧
    (∀ x∈W,(x∈P'↔d x<0) ∧ (x∈F'↔0<d x) ∧ (x∈S'↔d x=0)) ∧
    (∀ x∈U,(x∈P'↔x∈P) ∧ (x∈F'↔x∈F) ∧ (x∈S'↔x∉P ∧ x∉F)) := by
  dsimp only
  let P' := actualS1BandPast W U P d
  let F' := actualS1BandFuture W U F d
  let S' := actualS1BandInterface W U P F d
  have opW : IsOpen (W ∩ {x | d x<0}) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨w,h⟩
    have W' : W∈𝓝 x := oW.mem_nhds w
    have d' := (dC x w).continuousAt W'
    have E := d'.tendsto.eventually (Iio_mem_nhds h)
    filter_upwards [W',E] with y Y D
    exact ⟨Y,D⟩
  have ofW : IsOpen (W ∩ {x | 0<d x}) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨w,h⟩
    have W' : W∈𝓝 x := oW.mem_nhds w
    have d' := (dC x w).continuousAt W'
    have E := d'.tendsto.eventually (Ioi_mem_nhds h)
    filter_upwards [W',E] with y Y D
    exact ⟨Y,D⟩
  have oP' : IsOpen P' := (oU.inter oP).union opW
  have oF' : IsOpen F' := (oU.inter oF).union ofW
  have wP (x : M) (wx : x∈W) : x∈P'↔d x<0 := by
    constructor
    · rintro (⟨U',P₀⟩|⟨_,D⟩)
      · exact (pl x ⟨U',wx⟩).mpr P₀
      · exact D
    · exact fun D => Or.inr ⟨wx,D⟩
  have wF (x : M) (wx : x∈W) : x∈F'↔0<d x := by
    constructor
    · rintro (⟨U',F₀⟩|⟨_,D⟩)
      · exact (fu x ⟨U',wx⟩).mpr F₀
      · exact D
    · exact fun D => Or.inr ⟨wx,D⟩
  have uP (x : M) (ux : x∈U) : x∈P'↔x∈P := by
    constructor
    · rintro (⟨_,P₀⟩|⟨W',D⟩)
      · exact P₀
      · exact (pl x ⟨ux,W'⟩).mp D
    · exact fun h=>Or.inl ⟨ux,h⟩
  have uF (x : M) (ux : x∈U) : x∈F'↔x∈F := by
    constructor
    · rintro (⟨_,F₀⟩|⟨W',D⟩)
      · exact F₀
      · exact (fu x ⟨ux,W'⟩).mp D
    · exact fun h=>Or.inl ⟨ux,h⟩
  refine ⟨oP',oF',(oP'.union oF').isClosed_compl,?_,?_,?_,?_⟩
  · rw [Set.disjoint_left]
    intro x px fx
    have E : x∈U∪W := by rw [cover]; exact mem_univ x
    rcases E with ux|wx
    · exact Set.disjoint_left.mp PF ((uP x ux).mp px) ((uF x ux).mp fx)
    · exact ((wP x wx).mp px).not_ge ((wF x wx).mp fx).le
  · exact union_compl_self (P'∪F')
  · intro x hx
    refine ⟨wP x hx,wF x hx,?_⟩
    change (¬(x∈P'∨x∈F')) ↔ d x=0
    rw [wP x hx,wF x hx]
    constructor
    · intro H
      exact le_antisymm (le_of_not_gt (fun E=>H (Or.inr E)))
        (le_of_not_gt (fun E=>H (Or.inl E)))
    · intro H
      simp [H]
  · intro x hx
    refine ⟨uP x hx,uF x hx,?_⟩
    change (¬(x∈P'∨x∈F')) ↔ x∉P ∧ x∉F
    rw [uP x hx,uF x hx,not_or]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_band_far_from_old_height_preserves_both_signs
#print axioms EMClassification.Tod4.actualS1_actual_artificial_rims_do_not_create_a_graph
#print axioms EMClassification.Tod4.actualS1_new_side_partition_glues_on_the_actual_open_band
