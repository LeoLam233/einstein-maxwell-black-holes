import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The compact exhaustion uses one diagonal subsequence for
all the actual chart jet receipts, not independent sequences
for separate physical regions or derivative orders. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualGraph_one_diagonal_for_all_exhaustion_readouts
    (X : ℕ→Type*) [∀ k,TopologicalSpace (X k)] (v : ∀ k,ℕ→X k)
    (E : ∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→
      ∃ (s : ℕ→ℕ) (a : X k),StrictMono s ∧ Tendsto (fun n=>v k (r (s n))) atTop (𝓝 a)) :
    ∃ (d : ℕ→ℕ) (a : ∀ k,X k),StrictMono d ∧
      ∀ k,Tendsto (fun n=>v k (d n)) atTop (𝓝 (a k)) := by
  classical
  let Seq := {f : ℕ→ℕ// StrictMono f}
  have E' (k : ℕ) (r : Seq) :
      ∃ (s : Seq) (a : X k),Tendsto (fun n=>v k (r.val (s.val n))) atTop (𝓝 a) := by
    obtain ⟨s,a,S,h⟩ := E k r.val r.property
    exact ⟨⟨s,S⟩,a,h⟩
  choose s a Ha using E'
  let r : ℕ→Seq := Nat.rec ⟨id,strictMono_id⟩
    (fun k f=>⟨f.val∘(s k f).val,f.property.comp (s k f).property⟩)
  have step (k n : ℕ) : (r (k+1)).val n=(r k).val ((s k (r k)).val n) := rfl
  have lower (f : Seq) (n : ℕ) : n≤f.val n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (f.property (Nat.lt_succ_self n)))
  have factor (b : ℕ) : ∀ c≤b,∀ m,∃ n≥m,(r c).val n=(r b).val m := by
    induction b with
    | zero =>
      intro c h m
      have z : c=0 := Nat.eq_zero_of_le_zero h
      subst c
      exact ⟨m,le_rfl,rfl⟩
    | succ b ih =>
      intro c h m
      by_cases q : c=b+1
      · subst c; exact ⟨m,le_rfl,rfl⟩
      have le : c≤b := Nat.le_of_lt_succ (lt_of_le_of_ne h q)
      obtain ⟨n,hn,e⟩ := ih c le ((s b (r b)).val m)
      exact ⟨n,(lower (s b (r b)) m).trans hn,e.trans (step b m).symm⟩
  let d := fun n=>(r n).val n
  have ds : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (r n).val n<(r (n+1)).val (n+1)
    rw [step]
    exact (r n).property ((Nat.lt_succ_self n).trans_le (lower (s n (r n)) (n+1)))
  refine ⟨d,fun k=>a k (r k),ds,?_⟩
  intro k
  have lat (n : ℕ) (h : k+1≤n) : ∃ j≥n,(r (k+1)).val j=d n := factor n (k+1) h n
  let q : ℕ→ℕ := fun n=>if h : k+1≤n then Classical.choose (lat n h) else 0
  have G : ∀ᶠ n in atTop,n≤q n ∧ (r (k+1)).val (q n)=d n := by
    filter_upwards [eventually_ge_atTop (k+1)] with n H
    change n≤(if h : k+1≤n then Classical.choose (lat n h) else 0) ∧
      (r (k+1)).val (if h : k+1≤n then Classical.choose (lat n h) else 0)=d n
    rw [dite_eq_left H]
    exact Classical.choose_spec (lat n H)
  have Q : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [G,eventually_ge_atTop b] with n I J
    exact J.trans I.1
  have S : Tendsto (fun n=>v k ((r (k+1)).val n)) atTop (𝓝 (a k (r k))) := by
    simp only [step]
    exact Ha k (r k)
  refine (S.comp Q).congr' ?_
  filter_upwards [G] with n H
  exact congrArg (v k) H.2

theorem actualGraph_same_global_limit_reads_matching_local_values
    {B : Type*} (P : ℕ→Set B) (v : ℕ→B→ℝ) (d : ℕ→ℕ) (w : ℕ→B→ℝ)
    (cover : ∀ x,∃ k,x∈P k)
    (H : ∀ k x,x∈P k→Tendsto (fun n=>v (d n) x) atTop (𝓝 (w k x))) :
    ∃ u : B→ℝ,(∀ k x,x∈P k→u x=w k x) ∧
      ∀ x,Tendsto (fun n=>v (d n) x) atTop (𝓝 (u x)) := by
  classical
  let q := fun x=>Classical.choose (cover x)
  have hq (x : B) : x∈P (q x) := Classical.choose_spec (cover x)
  let u := fun x=>w (q x) x
  exact ⟨u,fun k x hx=>tendsto_nhds_unique (H (q x) x (hq x)) (H k x hx),
    fun x=>H (q x) x (hq x)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_one_diagonal_for_all_exhaustion_readouts
#print axioms EMClassification.Tod4.actualGraph_same_global_limit_reads_matching_local_values