import TOD4_TOD5_S1_ACTUAL_THE_FINITE_GENUINE_NATIVE_PRESMOOTHING_PACKS_PAY_ONE_COMMON_SINH_AND_KEEP_HALF_THEIR_ACTUAL_TUBES_R4
import TOD4_TOD5_S1_ACTUAL_ON_THE_TRUE_STRICT_ANNULUS_A_SMOOTH_CUTOFF_DISPLACEMENT_PAYS_THE_SAME_MOVED_PHYSICAL_CONE_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTH_CUTOFF_DEFORMATION_JOINS_ITS_TRUE_CORE_AND_STRICT_OLD_ANNULUS_CONE_PRICES_R4
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_SIGNED_CLOCK_AND_TRUE_ANNULAR_CUTOFF_DEFINE_ONE_COMMON_DEFORMED_HEIGHT_IN_EVERY_WRITER_R2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory WedgeEdge
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 15400000 in
/-- After the large clock factor has been chosen on the genuine
finite rooms, choose the same small displacement for the old
interpolation annulus. Every physical donor then has one
positive moved-cone margin, even across that annulus, with half
of its original clock tube still available. -/
theorem actualS1_the_actual_finite_family_and_smooth_old_annulus_have_one_shared_cutoff_sinh_with_ae_donor_margin
    {I : Type*} [Fintype I]
    (Y V Vparent Inner Ann : I→Set SpaceModel)
    (Vo : ∀ i,IsOpen (V i)) (Io : ∀ i,IsOpen (Inner i)) (VP : ∀ i,V i⊆Vparent i)
    (AC : ∀ i,IsCompact (Ann i)) (AY : ∀ i,Ann i⊆Y i)
    (cover : ∀ i,V i⊆Inner i∪Ann i)
    (K : I→Set ActualS1NativeProductModel)
    (u χ : I→SpaceModel→ℝ) (τ : I→ActualS1NativeProductModel→ℝ)
    (g : I→ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (R : ∀ i,ActualS1NativePreSmoothingRoom (u i) (τ i) (g i) (Y i) (Vparent i) (K i))
    (valid : ∀ i x,x∈Y i→χ i x∈Icc (0:ℝ) 1)
    (one : ∀ i x,x∈Inner i→χ i x=1)
    (diff : ∀ i x,x∈Ann i→DifferentiableAt ℝ (u i) x)
    (dS : ∀ i a x,x∈Ann i→ContDiffAt ℝ ∞ (fun x=> -(χ i x*Real.sinh (a*τ i (u i x,x)))) x)
    (m : ℝ) (m₀ : 0<m)
    (old : ∀ i x,x∈Ann i→∀ v : ActualS1NativeProductModel,g i (u i x,x) v v≤0→g i (u i x,x) v (1,0)<0→
      m*‖v‖≤v.1-fderiv ℝ (u i) x v.2) :
    ∃ a>0,∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,∃ δ>0,∀ i,
      let w := fun x=>u i x-ε*(χ i x*Real.sinh (a*τ i (u i x,x)))
      (∀ x∈Y i,|w x-u i x|≤(R i).tube/2∧(w x,x)∈K i)∧
      ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (V i),∀ v : ActualS1NativeProductModel,
        g i (w x,x) v v≤0→g i (w x,x) v (1,0)<0→
          δ*‖v‖≤v.1-fderiv ℝ w x v.2 := by
  classical
  obtain ⟨a,a₀,eps,eps₀,c,c₀,core⟩ :=
    actualS1_the_same_finite_true_native_presmoothing_rooms_supply_one_common_moved_conormal_and_retain_half_each_clock_tube
      Y Vparent K u τ g R
  let d := fun (i : I) (x : SpaceModel)=> -(χ i x*Real.sinh (a*τ i (u i x,x)))
  have mh (i : I) :=
    actualS1_an_actual_smooth_cutoff_displacement_on_the_old_strict_annulus_pays_a_moved_conormal_margin
      (u i) (d i) (Ann i) (AC i) (diff i) (dS i a) (K i) (g i)
      (R i).C (R i).metricLip (R i).tube (R i).κ m (R i).tube_pos (R i).κ_pos m₀
      (fun x X=> (R i).buffer x (AY i X)) (R i).vertical
      (fun q Q v=>(R i).symmetric q Q (1,0) v)
      (by simpa only [neg_mul] using (R i).futureCone) (old i)
  choose e e₀ ann using mh
  obtain ⟨s,s₀,_,_,cap⟩ := actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
    (Finset.univ : Finset I) e e e (fun _=>0) (fun _=>0) (fun _=>0)
    (fun i _=>e₀ i) (fun i _=>e₀ i) (fun i _=>e₀ i)
  refine ⟨a,a₀,min eps s,lt_min eps₀ s₀,?_⟩
  intro ε E
  let b := ε*a*c/4
  have b₀ : 0<b := div_pos (mul_pos (mul_pos E.1 a₀) c₀) (by norm_num)
  refine ⟨min b (m/4),lt_min b₀ (div_pos m₀ (by norm_num)),?_⟩
  intro i w
  have E' : ε∈Ioo (0:ℝ) eps := ⟨E.1,E.2.trans_le (min_le_left _ _)⟩
  have Ei : ε∈Ioo (0:ℝ) (e i) := ⟨E.1,E.2.trans_le
    ((min_le_right _ _).trans (cap i (Finset.mem_univ i)).1)⟩
  let h := originalTemporalHeightDeformation (u i) (τ i) a ε
  refine ⟨?_,?_⟩
  · intro x X
    have χX := valid i x X
    have hpos := ((core ε E' i).1 x X).1
    have B := actualS1_the_true_base_cutoff_does_not_increase_the_signed_sinh_vertical_displacement
      (u i x) (τ i (u i x,x)) (χ i x) a ε χX.1 χX.2
    have root : |h x-u i x|=|ε*Real.sinh (a*τ i (u i x,x))| := by
      change |(u i x-ε*Real.sinh (a*τ i (u i x,x)))-u i x|=_
      rw [show (u i x-ε*Real.sinh (a*τ i (u i x,x)))-u i x=
        -(ε*Real.sinh (a*τ i (u i x,x))) by ring,abs_neg]
    change |h x-u i x|≤(R i).tube/2 at hpos
    rw [root] at hpos
    have price : |w x-u i x|≤(R i).tube/2 := B.trans hpos
    exact ⟨price,(R i).buffer x X _ (price.trans (half_lt_self (R i).tube_pos).le)⟩
  · let O' := V i∩Inner i
    have AO : IsOpen O' := (Vo i).inter (Io i)
    have incl : V i⊆O'∪Ann i := fun x X=>(cover i X).elim (fun Z=>Or.inl ⟨X,Z⟩) Or.inr
    have eq : EqOn w h O' := by
      intro x X
      change _=u i x-ε*Real.sinh (a*τ i (u i x,x))
      simp only [w,one i x X.2,one_mul]
    have hAe : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict O',
        ∀ v : ActualS1NativeProductModel,g i (h x,x) v v≤0→g i (h x,x) v (1,0)<0→
          b*‖v‖≤v.1-fderiv ℝ h x v.2 :=
      (((core ε E' i).2).mono (fun _ H=>H.2.2)).filter_mono
        (ae_mono (Measure.restrict_mono (inter_subset_left.trans (VP i)) le_rfl))
    have W : w=fun x=>u i x+ε*d i x := by
      funext x
      dsimp only [w,d]
      ring
    have ann' : ∀ x∈Ann i,∀ v : ActualS1NativeProductModel,‖v‖=1→g i (w x,x) v v≤0→
        g i (w x,x) v (1,0)≤0→m/4≤v.1-fderiv ℝ w x v.2 := by
      rw [W]
      exact (ann i ε Ei).2
    exact (actualS1_same_native_cutoff_height_pays_one_full_ae_conormal_price_with_its_smaller_of_two_original_margins
      (V i) O' (Ann i) incl AO (Vo i) w h (g i) b (m/4) b₀ (by positivity) eq hAe ann').2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_actual_finite_family_and_smooth_old_annulus_have_one_shared_cutoff_sinh_with_ae_donor_margin
