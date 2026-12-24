import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_COMMON_INTERVAL
import TOD4_S1_ACTUAL_TIMELIKE_AUXILIARY_VERTICAL_CLOCK_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Genuine composition and reversal on a finite native time box.
No global flow or extension to times outside the chart is needed:
both competing arcs solve the same ordinary vector field on a
common larger interval. -/
theorem actualS1_true_local_temporal_arcs_have_same_triangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→E) (O U : Set E) (Oo : IsOpen O) (FS : ContDiffOn ℝ 1 F O)
    (r : ℝ) (r0 : 0<r) (Φ : E×ℝ→E)
    (Z : ∀ x∈U,Φ (x,0)=x)
    (T : ∀ x∈U,∀ t∈Ioo (-(3*r)) (3*r),Φ (x,t)∈O ∧
      HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t) :
    ∀ x∈U,∀ y∈U,∀ s∈Icc (-r) r,Φ (x,s)=y→∀ t∈Icc (-r) r,
      Φ (y,t)=Φ (x,s+t) := by
  intro x X y Y s S H t Tl
  let J := Ioo (-(2*r)) (2*r)
  have Jo : IsOpen J := isOpen_Ioo
  have Jconn : IsPreconnected J := (convex_Ioo _ _).isPreconnected
  have J0 : (0:ℝ)∈J := ⟨by linarith only [r0],by positivity⟩
  have JT : t∈J := ⟨by linarith only [Tl.1,r0],by linarith only [Tl.2,r0]⟩
  let f := fun t : ℝ=>Φ (y,t)
  let g := fun t : ℝ=>Φ (x,s+t)
  have relax (u : ℝ) (A : u∈J) : u∈Ioo (-(3*r)) (3*r) :=
    ⟨by linarith only [A.1,r0],by linarith only [A.2,r0]⟩
  have hs (u : ℝ) (A : u∈J) : s+u∈Ioo (-(3*r)) (3*r) :=
    ⟨by linarith only [A.1,S.1],by linarith only [A.2,S.2]⟩
  have fD (u : ℝ) (V : u∈J) : HasDerivAt f (F (f u)) u :=
    (T y Y u (relax u V)).2
  have gD (u : ℝ) (V : u∈J) : HasDerivAt g (F (g u)) u := by
    have HD : HasDerivAt (fun v : ℝ=>s+v) 1 u := (hasDerivAt_id u).const_add s
    have h := (T x X (s+u) (hs u V)).2.scomp u HD
    change HasDerivAt ((fun q : ℝ=>Φ (x,q))∘(fun q=>s+q)) (F (Φ (x,s+u))) u
    simpa only [one_smul,Function.comp_apply] using h
  have ODE (u : ℝ) (V : u∈J) : ContDiffAt ℝ 1 F (f u) :=
    FS.contDiffAt (Oo.mem_nhds (T y Y u (relax u V)).1)
  have h0 : f 0=g 0 := by dsimp only [f,g]; rw [Z y Y,add_zero,H]
  exact horizon_actual_slice_ode_unique_on_common_open_interval F Jo Jconn f g fD gD ODE
    J0 h0 JT

/-- The same original time runs at speed one along a local
vertical arc on both signed sides of the central zero slice. -/
theorem actualS1_true_local_temporal_arc_reads_same_signed_clock
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (F : SpaceTimeModel→SpaceTimeModel)
    (τ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : ℝ) (r0 : 0<r) (Z : Φ (x,0)=x)
    (D : ∀ t∈Ioo (-r) r,HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t)
    (clock : ∀ t∈Ioo (-r) r,∃ L : SpaceTimeModel→L[ℝ]ℝ,
      HasFDerivAt τ L (Φ (x,t)) ∧ L (F (Φ (x,t)))=1) :
    ∀ t∈Ioo (-r) r,τ (Φ (x,t))=τ x+t := by
  intro t T
  let u := fun s=>Φ (x,s)
  have Uc : ContinuousOn (τ∘u) (Ioo (-r) r) := by
    intro s S
    obtain ⟨L,H,_⟩ := clock s S
    have Hc : ContinuousAt τ (u s) := H.continuousAt
    have Hu : ContinuousAt u s := (D s S).continuousAt
    have C : ContinuousAt (τ∘u) s := Hc.comp Hu
    exact C.continuousWithinAt
  have Z' : u 0=x := Z
  rcases le_total 0 t with E|E
  · have I : Icc (0:ℝ) t⊆Ioo (-r) r := by
      intro s S
      exact ⟨(neg_lt_zero.mpr r0).trans_le S.1,S.2.trans_lt T.2⟩
    have H := actualS1_clock_runs_by_the_same_actual_flow_parameter τ u F 0 t E (Uc.mono I)
      (fun s S=>D s (I (Ioo_subset_Icc_self S))) (fun s S=>clock s (I (Ioo_subset_Icc_self S)))
    rw [Z'] at H
    change τ (Φ (x,t))-τ x=t-0 at H
    linarith only [H]
  · have I : Icc t (0:ℝ)⊆Ioo (-r) r := by
      intro s S
      exact ⟨T.1.trans_le S.1,S.2.trans_lt r0⟩
    have H := actualS1_clock_runs_by_the_same_actual_flow_parameter τ u F t 0 E (Uc.mono I)
      (fun s S=>D s (I (Ioo_subset_Icc_self S))) (fun s S=>clock s (I (Ioo_subset_Icc_self S)))
    rw [Z'] at H
    change τ x-τ (Φ (x,t))=0-t at H
    linarith only [H]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_local_temporal_arcs_have_same_triangle
#print axioms EMClassification.Tod4.actualS1_true_local_temporal_arc_reads_same_signed_clock
