import TOD4_TOD5_GRAPH_ACTUAL_BOUNDED_STATIONARY_HEIGHT_OWNS_ONE_COROTATING_STRIP_GRAPH_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A uniquely identified true corotating contact is smooth in
the original common angular/normal receiving chart. No independent
continuity of the regraphed height is needed: the implicit germ
stays in the same strip and the genuine uniqueness identifies it. -/
theorem actualGraph_unique_true_corotating_contact_is_smooth_over_its_same_receiving_strip
    (f : E×ℝ→ℝ) (v : E→ℝ) (U : Set E) (Uo : IsOpen U) (a b : ℝ)
    (vI : ∀ x∈U,v x∈Ioo a b)
    (F : ∀ x∈U,ContDiffAt ℝ ∞ f (x,v x))
    (root : ∀ x∈U,f (x,v x)=0)
    (unique : ∀ x∈U,∀ t∈Ioo a b,f (x,t)=0→t=v x)
    (positive : ∀ x∈U,0<fderiv ℝ f (x,v x) (0,1)) :
    ContDiffOn ℝ ∞ v U := by
  intro p P
  let q := (p,v p)
  let c : ℝ := fderiv ℝ f q (0,1)
  have c0 : c≠0 := (positive p P).ne'
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let A : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have eq : (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ E ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ f q (0,t)=c*t
    rw [show ((0,t):E×ℝ)=t • ((0,1):E×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  have inv : ((fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    rw [eq]
    exact ⟨A,rfl⟩
  have FS : ContDiffAt ℝ ∞ f q := F p P
  let g := FS.implicitFunction (by decide) inv
  have gs : ContDiffAt ℝ ∞ g p := FS.contDiffAt_implicitFunction _ _
  have read : ∀ᶠ z in 𝓝 q,f z=f q ↔ g z.1=z.2 :=
    FS.eventually_apply_eq_iff_implicitFunction _ _
  have g0 : g p=v p := read.self_of_nhds.mp rfl
  have point : ContinuousAt (fun x=>(x,g x)) p := continuousAt_id.prodMk gs.continuousAt
  have yes : Tendsto (fun x=>(x,g x)) (𝓝 p) (𝓝 q) := by
    simpa only [g0] using point.tendsto
  have inI : ∀ᶠ x in 𝓝 p,g x∈Ioo a b := gs.continuousAt.tendsto.eventually
    (g0.symm ▸ isOpen_Ioo.mem_nhds (vI p P))
  have E : v=ᶠ[𝓝 p] g := by
    filter_upwards [Uo.eventually_mem P,inI,yes.eventually read] with x X I C
    have Z : f (x,g x)=0 := (C.mpr rfl).trans (root p P)
    exact (unique x X (g x) I Z).symm
  exact (gs.congr_of_eventuallyEq E).contDiffWithinAt

/-- On the original corotating receiving strip, the height graph
selected by its transverse physical intersections is literally
the original stationary height, reparametrized once per vertical. -/
theorem actualGraph_same_bounded_stationary_height_smoothly_regraphs_on_corotating_strip
    (h : E→ℝ) (j : E×ℝ→E) (U : Set E) (Uo : IsOpen U) (B : ℝ) (B0 : 0≤B) :
    let a := -(B+1)
    let b := B+1
    let f := fun p=>p.2-h (j p)
    (ContDiffOn ℝ ∞ f (U×ˢ Ioo (a-1) (b+1))) →
    (∀ x∈U,∀ t∈Icc a b,|h (j (x,t))|≤B) →
    (∀ x∈U,∀ t∈Ioo a b,t=h (j (x,t))→0<fderiv ℝ f (x,t) (0,1)) →
    ∃ v : E→ℝ,ContDiffOn ℝ ∞ v U ∧
      ∀ x∈U,v x∈Ioo a b ∧ v x=h (j (x,v x)) ∧
        (∀ t∈Icc a b,t=h (j (x,t))→t=v x) := by
  classical
  intro a b f F Bnd V
  let Q := U×ˢ Ioo (a-1) (b+1)
  have Qo : IsOpen Q := Uo.prod isOpen_Ioo
  have ab (t : ℝ) (T : t∈Icc a b) : t∈Ioo (a-1) (b+1) := by
    exact ⟨by linarith only [T.1],by linarith only [T.2]⟩
  have strip (x : E) (X : x∈U) : ∃! t : ℝ,t∈Ioo a b ∧ t=h (j (x,t)) := by
    have c : ContinuousOn (fun t=>f (x,t)) (Icc a b) := F.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t T=>⟨X,ab t T⟩)
    have C : ContinuousOn (h ∘ fun t=>j (x,t)) (Icc a b) := by
      have H := continuousOn_id.sub c
      exact H.congr (fun t _=>by change h (j (x,t))=t-(t-h (j (x,t))); ring)
    apply actualGraph_bounded_stationary_height_meets_each_true_corotating_line_once
      h (fun t=>j (x,t)) B B0 C (Bnd x X)
    intro t T Y
    let W : ℝ→L[ℝ](E×ℝ) := ContinuousLinearMap.inr ℝ E ℝ
    have XQ : (x,t)∈Q := ⟨X,ab t ⟨T.1.le,T.2.le⟩⟩
    have DF := ((F.contDiffAt (Qo.mem_nhds XQ)).differentiableAt (by simp)).hasFDerivAt
    have JF : HasFDerivAt (fun s : ℝ=>(x,s)) W t := by
      have H : HasFDerivAt (fun s : ℝ=>(x,0)+W s) W t := W.hasFDerivAt.const_add (x,0)
      have L (s : ℝ) : (x,0)+W s=(x,s) := by simp [W]
      exact H.congr_of_eventuallyEq (Eventually.of_forall (fun s=>(L s).symm))
    refine ⟨fderiv ℝ f (x,t) (0,1),V x X t T Y,?_⟩
    exact (DF.comp t JF).hasDerivAt
  let v := fun x=>if X:x∈U then Classical.choose (ExistsUnique.exists (strip x X)) else 0
  have hv (x : E) (X : x∈U) : v x∈Ioo a b ∧ v x=h (j (x,v x)) := by
    simpa only [v,dite_eq_left X] using Classical.choose_spec (ExistsUnique.exists (strip x X))
  have uniq (x : E) (X : x∈U) (t : ℝ) (T : t∈Ioo a b) (R : t=h (j (x,t))) : t=v x :=
    ExistsUnique.unique (strip x X) ⟨T,R⟩ (hv x X)
  refine ⟨v,?_,fun x X=>⟨(hv x X).1,(hv x X).2,?_⟩⟩
  · exact actualGraph_unique_true_corotating_contact_is_smooth_over_its_same_receiving_strip
      f v U Uo a b (fun x X=>(hv x X).1)
      (fun x X=>F.contDiffAt (Qo.mem_nhds ⟨X,ab (v x) ⟨(hv x X).1.1.le,(hv x X).1.2.le⟩⟩))
      (fun x X=>sub_eq_zero.mpr (hv x X).2) (fun x X t T R=>uniq x X t T (sub_eq_zero.mp R))
      (fun x X=>V x X _ (hv x X).1 (hv x X).2)
  · intro t T R
    have L := (abs_le.mp (Bnd x X t T)).1
    have H := (abs_le.mp (Bnd x X t T)).2
    apply uniq x X t _ R
    exact ⟨by dsimp [a];linarith only [L,R],by dsimp [b];linarith only [H,R]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_unique_true_corotating_contact_is_smooth_over_its_same_receiving_strip
#print axioms EMClassification.Tod4.actualGraph_same_bounded_stationary_height_smoothly_regraphs_on_corotating_strip
