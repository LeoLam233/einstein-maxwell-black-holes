import C30RTod5OriginalNormalOrientationR2
import TOD4_TOD5_GRAPH_ACTUAL_ONE_REGULAR_TILTED_EVENT_PAYS_A_FIXED_CONVEX_COMPACT_PRESSURE_CHAMBER_FOR_ALL_NEARBY_ORIGINAL_METRICS_AND_GRAPH_CHORDS_R3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_real_joint_graph_pressure_is_continuous_on_its_unchanged_chart
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel))
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0) :
    ContinuousOn (actualGraphJointParameterPressure G) (actualGraphJointPressureEvent ⁻¹' U) := by
  let D := actualGraphJointPressureEvent ⁻¹' U
  let H := fun z : ℝ×ActualGraphFullJet=>G z.1 (actualGraphNativeFullJetEvent z.2)
  let Q := fun z=>(H z)⁻¹
  let p (i : Ix3) (z : ℝ×ActualGraphFullJet) := z.2.2.2 i
  have w : ContDiff ℝ ∞ actualGraphJointPressureEvent :=
    contDiff_fst.prodMk (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.comp contDiff_snd)
  have h (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>H z i j) D :=
    (smooth i j).comp w.contDiffOn (fun _ Z=>Z)
  have q (i j : Ix4) : ContinuousOn (fun z=>Q z i j) D :=
    (actualMatrix_inverse_coefficient_contDiffOn D H h (fun z Z=>(det (actualGraphJointPressureEvent z) Z).ne) i j).continuousOn
  have g (i : Ix3) : ContinuousOn (p i) D :=
    (((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).continuous.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn)
  let lin (z : ℝ×ActualGraphFullJet) := ∑ j : Ix3,Q z 0 j.succ*p j z
  let sq (z : ℝ×ActualGraphFullJet) := ∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*p i z*p j z
  have l : ContinuousOn lin D := continuousOn_finset_sum _ (fun j _=>(q 0 j.succ).mul (g j))
  have s : ContinuousOn sq D := continuousOn_finset_sum _ (fun i _=>
    continuousOn_finset_sum _ (fun j _=>((q i.succ j.succ).mul (g i)).mul (g j)))
  exact (((continuousOn_const (c:=(0:ℝ))).sub (q 0 0)).add
    ((continuousOn_const (c:=(2:ℝ))).mul l)).sub s

/-- The fixed compact convex chamber for the **unrotated** original
R11 room. Its slope set is the preimage of the future Lorentz sheet
of the same frozen inverse metric. This result keeps all difference
quotient chords inside the open physical jet domain without requiring
the original stationary vector itself to be timelike. -/
theorem c30rTod5_original_common_physical_observer_chooses_the_true_native_compact_pressure_chamber
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0)
    (s h : ℝ) (x : SpaceModel) (X : (s,actualAxisRepack.symm (h,x))∈U)
    (sym : (G s (actualAxisRepack.symm (h,x))).transpose=G s (actualAxisRepack.symm (h,x)))
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,actualFillingPair4 (G s (actualAxisRepack.symm (h,x))) a b=graphMinkowskiPair (J a) (J b))
    (W : SpaceTimeModel)
    (Wtimelike : chartB (G s) (actualAxisRepack.symm (h,x)) W W<0)
    (Wfuture : 0<J W 0)
    (m M : ℝ) (m₀ : 0<m) :
    ∃ (E : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (r : ℝ)
      (K : Set ActualGraphFullJet) (O : Opens (ℝ×ActualGraphFullJet)),0<r ∧
      (∀ p : SpaceModel,
        let W := actualAxisRepack.symm (h,x)
        let θ := c30rLead14OriginalConormal p
        let P := stationaryGraphPressure (G s) (fun _ i=>p i) W
        P= -graphMinkowskiPair (J (E (-θ))) (J (E (-θ))) ∧
          stationaryGraphNormalCoord (G s) (fun _ i=>p i) W=(Real.sqrt P)⁻¹ • E (-θ)) ∧
      IsCompact K∧Convex ℝ K∧MapsTo actualGraphJointPressureEvent O U∧
      (∀ z∈O,0<actualGraphJointParameterPressure G z)∧closedBall s r×ˢK⊆O∧
      ∀ q∈closedBall s r,∀ y∈closedBall x r,∀ t∈closedBall h r,
      ∀ p∈closedBall (0:SpaceModel) M,m≤actualGraphJointParameterPressure G (q,y,t,p)→
        0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>W i))→(y,t,p)∈K := by
  let c : ℝ×(SpaceModel×ℝ) := (s,x,h)
  let ev : (ℝ×(SpaceModel×ℝ))→ℝ×SpaceTimeModel :=
    fun z=>(z.1,actualAxisRepack.symm (z.2.2,z.2.1))
  have ce : Continuous ev := continuous_fst.prodMk (actualAxisRepack.symm.continuous.comp
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))
  obtain ⟨b,b₀,Hb⟩ := Metric.isOpen_iff.mp (Uo.preimage ce) c X
  let b₁ := b/2
  have b₁₀ : 0<b₁ := half_pos b₀
  let dom := actualGraphJointPressureEvent ⁻¹' U
  have domO : IsOpen dom := Uo.preimage (continuous_fst.prodMk
    (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.continuous.comp continuous_snd))
  let P := actualGraphJointParameterPressure G
  have CP : ContinuousOn P dom :=
    c30rLead14_real_joint_graph_pressure_is_continuous_on_its_unchanged_chart G U smooth det
  let O : Opens (ℝ×ActualGraphFullJet) := ⟨dom∩P ⁻¹' Ioi (0:ℝ),CP.isOpen_inter_preimage domO isOpen_Ioi⟩
  let D := closedBall s b₁×ˢ(closedBall x b₁×ˢ(closedBall h b₁×ˢclosedBall (0:SpaceModel) M))
  have Dc : IsCompact D := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have Ds : D⊆dom := by
    rintro ⟨q,y,t,p⟩ Z
    change ev (q,y,t)∈U
    apply Hb
    have A := (mem_closedBall.mp Z.1).trans_lt (half_lt_self b₀)
    have B := (mem_closedBall.mp Z.2.1).trans_lt (half_lt_self b₀)
    have C := (mem_closedBall.mp Z.2.2.1).trans_lt (half_lt_self b₀)
    exact mem_ball.mpr (by simpa only [c,Prod.dist_eq,max_lt_iff] using And.intro A (And.intro B C))
  obtain ⟨δ,δ₀,d⟩ := Metric.uniformContinuousOn_iff.mp (Dc.uniformContinuousOn_of_continuous (CP.mono Ds))
    (m/4) (by positivity)
  let r := min b₁ (δ/2)
  have r₀ : 0<r := lt_min b₁₀ (half_pos δ₀)
  have r₁ : r≤b₁ := min_le_left _ _
  have r₂ : r<δ := (min_le_right _ _).trans_lt (half_lt_self δ₀)
  have E₀ : IsUnit (G s (actualAxisRepack.symm (h,x))).det :=
    isUnit_iff_ne_zero.mpr (det _ X).ne
  obtain ⟨E,Eq⟩ := c30rLead14_actual_original_inverse_reads_pressure_and_normal_in_one_future_sheet
    (G s) (actualAxisRepack.symm (h,x)) E₀ sym J F
  let Z := E.trans J
  let Q (p : SpaceModel) : ℝ :=
    -graphMinkowskiPair (Z (-(c30rLead14OriginalConormal p))) (Z (-(c30rLead14OriginalConormal p)))
  have EQ (p : SpaceModel) : P (s,x,h,p)=Q p := (Eq p).1
  let S := closedBall (0:SpaceModel) M ∩ {p | 0≤Z (-(c30rLead14OriginalConormal p)) 0 ∧ m/2≤Q p}
  obtain ⟨Sc,Sv⟩ := c30rLead14_actual_old_bounded_slope_future_chamber_is_compact_convex
    Z (m/2) M (by positivity)
  let K := closedBall x r×ˢ(closedBall h r×ˢS)
  have M₁ (q : ℝ) (y : SpaceModel) (t : ℝ) (p : SpaceModel)
      (a : q∈closedBall s r) (b : y∈closedBall x r)
      (c : t∈closedBall h r) (e : p∈closedBall (0:SpaceModel) M) :
      (q,y,t,p)∈D :=
    ⟨closedBall_subset_closedBall r₁ a,closedBall_subset_closedBall r₁ b,
      closedBall_subset_closedBall r₁ c,e⟩
  have L (q : ℝ) (y : SpaceModel) (t : ℝ) (p : SpaceModel)
      (a : q∈closedBall s r) (b : y∈closedBall x r)
      (c : t∈closedBall h r) (e : p∈closedBall (0:SpaceModel) M) :
      |P (q,y,t,p)-Q p|<m/4 := by
    have a' := (mem_closedBall.mp a).trans_lt r₂
    have b' := (mem_closedBall.mp b).trans_lt r₂
    have c' := (mem_closedBall.mp c).trans_lt r₂
    have R : dist (q,y,t,p) (s,x,h,p)<δ := by
      simpa only [Prod.dist_eq,dist_self,max_lt_iff] using And.intro a' (And.intro b' (And.intro c' δ₀))
    rw [←EQ,←Real.dist_eq]
    exact d (q,y,t,p) (M₁ q y t p a b c e) (s,x,h,p)
      ⟨mem_closedBall_self b₁₀.le,mem_closedBall_self b₁₀.le,mem_closedBall_self b₁₀.le,e⟩ R
  refine ⟨E,r,K,O,r₀,Eq,(isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod Sc),
    (convex_closedBall _ _).prod ((convex_closedBall _ _).prod Sv),fun _ z=>z.1,fun _ z=>z.2,?_,?_⟩
  · rintro ⟨q,y,t,p⟩ z
    have H := L q y t p z.1 z.2.1 z.2.2.1 z.2.2.2.1
    have P₀ : m/2≤Q p := z.2.2.2.2.2
    refine ⟨Ds (M₁ q y t p z.1 z.2.1 z.2.2.1 z.2.2.2.1),?_⟩
    change 0<P (q,y,t,p)
    linarith only [m₀,P₀,(abs_lt.mp H).1]
  · intro q a y b t c p e Pz time
    have H := L q y t p a b c e
    have mQ : m/2≤Q p := by linarith only [Pz,(abs_lt.mp H).2,m₀]
    have Pm : 0<stationaryGraphPressure (G s) (fun _ i=>p i)
        (actualAxisRepack.symm (h,x)) := by
      rw [(Eq p).1]
      change 0<Q p
      exact (half_pos m₀).trans_le mQ
    have timeZ : 0<Z (-(c30rLead14OriginalConormal p)) 0 :=
      c30rLead14_anchor_future_direction_coorients_the_entire_true_frozen_pressure_sheet
        (G s) (actualAxisRepack.symm (h,x)) W p sym E₀ Pm E J F (Eq p).2 Wtimelike Wfuture time
    exact ⟨b,c,e,timeZ.le,mQ⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_original_common_physical_observer_chooses_the_true_native_compact_pressure_chamber
