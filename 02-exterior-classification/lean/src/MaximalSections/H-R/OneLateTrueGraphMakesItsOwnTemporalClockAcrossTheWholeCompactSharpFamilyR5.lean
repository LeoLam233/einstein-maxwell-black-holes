import C30RTod5SameGraphSharpTemporalMarginR2
import C30RTod5ActualOriginalSharpOpenRoomHasEveryWrittenLorentzColumn
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_true_sharp_rank_factor_continuous_on_its_native_joint_parameter_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) :
    ContinuousOn (fun z : ℝ×SpaceTimeModel=>
      (c30rSourceL D Q p z.1 z.2)^(-(2/3):ℝ)*
        actualPhysicalD H Q.a Q.b Q.ψ z.1 (c30rSourceRoom D p z.2))
      (c30rTod5ActualOpenRawSharpRoom D Q p) := by
  intro z Z
  let J := fun q : ℝ×SpaceTimeModel=>(q.1,c30rOldData D Q p q.2)
  have Jc : ContinuousAt J z :=
    continuous_fst.continuousAt.prodMk
      ((c30rGenuineOriginalSourceDataSmooth D Q p z.2 Z.1).continuousAt.comp continuous_snd.continuousAt)
  have dC : ContinuousAt c30rDataRealD (J z) := by
    unfold c30rDataRealD
    fun_prop
  have rC : ContinuousAt c30rDataDen (J z) := by
    have h : 1+(J z).1≠0 := Z.2.1
    unfold c30rDataDen c30rSourceLambda
    fun_prop (disch:=assumption)
  have Rs : ContinuousAt (c30rDataL∘J) z :=
    (dC.comp Jc).div (rC.comp Jc) Z.2.2.1.ne'
  have Rp : 0<c30rDataL (J z) := div_pos Z.2.2.2 Z.2.2.1
  have powC : ContinuousAt (fun x : ℝ=>x^(-(2/3):ℝ)) (c30rDataL (J z)) :=
    (Real.contDiffAt_rpow_const_of_ne (n:=1) (p:=(-(2/3):ℝ)) Rp.ne').continuousAt
  have powJ : ContinuousAt (fun q : ℝ×SpaceTimeModel=>(c30rDataL (J q))^(-(2/3):ℝ)) z := by
    let a : ℝ×SpaceTimeModel→ℝ := c30rDataL ∘ J
    have aC : ContinuousAt a z := Rs
    have aP : ContinuousAt (fun x : ℝ=>x^(-(2/3):ℝ)) (a z) := powC
    exact (ContinuousAt.comp (f:=a) aP aC)
  have t : ContinuousAt (fun q : ℝ×SpaceTimeModel=>
      (c30rDataL (J q))^(-(2/3):ℝ)*c30rDataRealD (J q)) z :=
    powJ.mul (dC.comp Jc)
  apply (t.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually
    ((c30rInsideSourceOpen H p).mem_nhds Z.1)] with x X
  have C := c30rDataRealDEqualsOriginal D Q p x.1 x.2 X
  have E : c30rDataDen (J x)=1-c30rSourceLambda x.1*
      (-H.g (c30rSourceRoom D p x.2) (H.T (c30rSourceRoom D p x.2)) (H.T (c30rSourceRoom D p x.2))) := by
    have g : c30rSourceMetric D p x.2 0 0=H.g (c30rSourceRoom D p x.2)
        (H.T (c30rSourceRoom D p x.2)) (H.T (c30rSourceRoom D p x.2)) := by
      change H.g _ (mfderiv STModel STModel (c30rSourceRoom D p) x.2 (eAxis 0))
        (mfderiv STModel STModel (c30rSourceRoom D p) x.2 (eAxis 0))=_
      rw [c30rSourceClockIsOriginal D p x.2 X]
    change 1+c30rSourceLambda x.1*c30rSourceMetric D p x.2 0 0=_
    rw [g]
    ring
  have L : c30rDataL (J x)=c30rSourceL D Q p x.1 x.2 := by
    change c30rDataRealD (J x)/c30rDataDen (J x)=_
    rw [E,C]
    rfl
  simp only [L,C,J]

/-- On a genuine compact source room the physical rank multiplier
has a positive lower bound and a finite upper bound including s=0.
Here all three bounds are for the original Killing field and Ernst
potential, not bounds on the slopes of any candidate graph. -/
theorem c30rTod5_true_native_compact_sharp_room_pays_its_own_positive_rank_and_old_Killing_bounds
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (K : Set SpaceTimeModel) (Kc : IsCompact K)
    (src : ∀ z∈K,c30rInsideSource H p z)
    (f1 : ∀ z∈K,-H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1) :
    let A := fun s z=>(c30rSourceL D Q p s z)^(-(2/3):ℝ)*
      actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z)
    ∃ a b M : ℝ,0<a∧0<b∧0≤M ∧ ∀ z∈K,
      |sharpNorm (c30rSourceMetric D p z) stationTime|≤M ∧ ∀ s∈Icc (0:ℝ) 1,a≤A s z∧A s z≤b := by
  intro A
  let P : Set (ℝ×SpaceTimeModel) := Icc (0:ℝ) 1×ˢK
  have PC : IsCompact P := isCompact_Icc.prod Kc
  have PO : P⊆c30rTod5ActualOpenRawSharpRoom D Q p := by
    intro z Z
    exact c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q p z.2 (src z.2 Z.2) z.1 Z.1 (Or.inr (f1 z.2 Z.2))
  have AP (z : ℝ×SpaceTimeModel) (Z : z∈P) : 0<A z.1 z.2 := by
    have d : 0<c30rDataRealD (z.1,c30rOldData D Q p z.2) := (PO Z).2.2.2
    rw [c30rDataRealDEqualsOriginal D Q p z.1 z.2 (src z.2 Z.2)] at d
    have l := ((c30rPhysicalLUniformFloor D Q p z.2 (f1 z.2 Z.2)).1).trans_le
      ((c30rPhysicalLUniformFloor D Q p z.2 (f1 z.2 Z.2)).2 z.1 Z.1).2
    exact mul_pos (Real.rpow_pos_of_pos l _) d
  by_cases h : K.Nonempty
  · obtain ⟨x,X⟩ := h
    have PN : P.Nonempty := ⟨(0,x),⟨by norm_num,X⟩⟩
    let F : ℝ×SpaceTimeModel→ℝ := fun z=>A z.1 z.2
    have AC : ContinuousOn F P :=
      (c30rTod5_true_sharp_rank_factor_continuous_on_its_native_joint_parameter_room D Q p).mono PO
    obtain ⟨d,dP,dl⟩ := PC.exists_isMinOn PN AC
    obtain ⟨e,eP,eu⟩ := PC.exists_isMaxOn PN AC
    let g : SpaceTimeModel→ℝ := fun z=>sharpNorm (c30rSourceMetric D p z) stationTime
    have gs : ContinuousOn g K := by
      intro z Z
      have gg (i j : Ix4) : ContinuousAt (fun x=>c30rSourceMetric D p x i j) z :=
        (contDiffAt_pi.mp (contDiffAt_pi.mp (c30rGenuineOriginalSourceDataSmooth D Q p z (src z Z)).fst i) j).continuousAt
      have eq (w : SpaceTimeModel) : g w= -(c30rSourceMetric D p w) 0 0 := by
        simp [g,sharpNorm,stationTime,Matrix.mulVec,dotProduct]
      exact ((gg 0 0).neg.congr_of_eventuallyEq (Eventually.of_forall eq)).continuousWithinAt
    obtain ⟨f,fK,fM⟩ := Kc.exists_isMaxOn (show K.Nonempty from ⟨x,X⟩) gs.abs
    have high₀ : 0<F e := AP e eP
    have low₀ : 0<F d := AP d dP
    have data (z : SpaceTimeModel) (Z : z∈K) :
        |g z|≤|g f| ∧ ∀ s∈Icc (0:ℝ) 1,F d≤F (s,z)∧F (s,z)≤F e := by
      refine ⟨fM Z,?_⟩
      intro s S
      have SZ : (s,z)∈P := ⟨S,Z⟩
      exact ⟨dl SZ,eu SZ⟩
    exact ⟨F d,F e,|g f|,low₀,high₀,abs_nonneg _,data⟩
  · refine ⟨1,1,0,one_pos,one_pos,le_rfl,?_⟩
    intro z Z
    exact (h ⟨z,Z⟩).elim

/-- One late graph, chosen before any varying estimates, supplies
the temporal clock on every one of the finite genuine source rooms.
It is temporal at all actual stationary heights of the retained
events, with the same reserve for all nearby physical parameters.
No slope bound on the moving family or temporal original coordinate
is assumed. The positive pressure of the late graph can be paid by
the actual comparison gap of that same graph. -/
theorem c30rTod5_one_late_original_height_is_one_fixed_temporal_clock_for_all_nearby_sharp_core_graphs
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {I : Type*} [Fintype I] (p : I→C30RBase H) (K : I→Set SpaceTimeModel)
    (Kc : ∀ i,IsCompact (K i))
    (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z)
    (f1 : ∀ i z,z∈K i→
      -H.g (c30rSourceRoom D (p i) z) (H.T (c30rSourceRoom D (p i) z)) (H.T (c30rSourceRoom D (p i) z))<1)
    (t : ℕ→ℝ) (s₀ : ℝ) (lim : Tendsto t atTop (𝓝 s₀))
    (w : ℕ→I→SpaceModel→ℝ) (k : ℝ) (k0 : 0<k) (r : ℕ)
    (param : ∀ n≥r,t n∈Icc (0:ℝ) 1)
    (diff : ∀ n≥r,∀ i z,z∈K i→DifferentiableAt ℝ (w n i) (actualAxisRepack z).2)
    (floor : ∀ n≥r,∀ i z,z∈K i→k≤stationaryGraphPressure
      (c30rGSharpFromOriginal D Q (p i) (t n)) (c30rHeightSlope (w n i)) z) :
    ∃ n≥r,∃ ε>0,|t n-s₀|<ε ∧ ∃ u>0,∀ s∈Icc (0:ℝ) 1,|s-s₀|<ε→
      ∀ i z,z∈K i→∀ c h : ℝ,
      u≤graphActualClockSquare (c30rGSharpFromOriginal D Q (p i) s)
        (c30rTod5TrueComparisonClock (w n i) c) (z+h • eAxis 0) := by
  classical
  choose a b m a0 b0 m0 AB using fun i=>
    c30rTod5_true_native_compact_sharp_room_pays_its_own_positive_rank_and_old_Killing_bounds
      D Q (p i) (K i) (Kc i) (src i) (f1 i)
  let h₀ := (1+∑ i : I,(a i)⁻¹)⁻¹
  let H₀ := 1+∑ i : I,b i
  let M₀ := ∑ i : I,m i
  have P : 0<1+∑ i : I,(a i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>inv_nonneg.mpr (a0 i).le))
  have hP : 0<h₀ := inv_pos.mpr P
  have HP : 0<H₀ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(b0 i).le))
  have MP : 0≤M₀ := Finset.sum_nonneg (fun i _=>m0 i)
  have ai (i : I) : h₀≤a i := by
    have E : (a i)⁻¹≤1+∑ j : I,(a j)⁻¹ :=
      (Finset.single_le_sum (fun j _=>inv_nonneg.mpr (a0 j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    simpa only [h₀,inv_inv] using (inv_le_inv₀ P (inv_pos.mpr (a0 i))).mpr E
  have bi (i : I) : b i≤H₀ :=
    (Finset.single_le_sum (fun j _=>(b0 j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mi (i : I) : m i≤M₀ := Finset.single_le_sum (fun j _=>m0 j) (Finset.mem_univ i)
  let ε := h₀*k/(32*(1+M₀))
  have Mpos : 0<1+M₀ := by linarith only [MP]
  have eP : 0<ε := div_pos (mul_pos hP k0) (mul_pos (by norm_num) Mpos)
  have ev : {s : ℝ | |s-s₀|<ε}∈𝓝 s₀ := by
    have E : ball s₀ ε⊆{s : ℝ | |s-s₀|<ε} := by
      intro s S
      change |s-s₀|<ε
      simpa only [mem_ball,Real.dist_eq] using S
    exact mem_of_superset (ball_mem_nhds s₀ eP) E
  obtain ⟨R,N⟩ := eventually_atTop.mp (lim.eventually ev)
  let n := max r R
  have N₁ : r≤n := le_max_left _ _
  have N₂ : |t n-s₀|<ε := N n (le_max_right _ _)
  let u := h₀*k/(2*H₀)
  have uP : 0<u := div_pos (mul_pos hP k0) (by positivity)
  refine ⟨n,N₁,ε,eP,N₂,u,uP,?_⟩
  intro s S E i z Z c h
  have diffS : |s-t n|≤2*ε := by
    have j : |s-t n|≤|s-s₀|+|t n-s₀| := by
      calc
        |s-t n| = |(s-s₀)+(s₀-t n)| := by congr 1; ring
        _ ≤ |s-s₀|+|s₀-t n| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm s₀ (t n)]
    linarith only [j,E,N₂]
  have tol : 4*(1+M₀)*|s-t n|≤h₀*k/2 := by
    have cancel : 4*(1+M₀)*(2*ε)=h₀*k/4 := by
      dsimp only [ε]
      field_simp [Mpos.ne'] <;> ring
    have tr := mul_le_mul_of_nonneg_left diffS (mul_nonneg (by norm_num : (0:ℝ)≤4) Mpos.le)
    rw [cancel] at tr
    linarith only [tr,mul_nonneg hP.le k0.le]
  let q := p i
  let u₀ := w n i
  have srcz := src i z Z
  have one : (1,z)∈c30rTod5ActualOpenRawSharpRoom D Q q :=
    c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q q z srcz 1 (by norm_num) (Or.inl rfl)
  have det₁ :=
    (c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q q).2.2 (1,z) one
  have det : IsUnit (c30rSourceMetric D q z).det :=
    c30rOriginalUnit_of_sharp (c30rSourceMetric D q z) stationTime (c30rSourceLambda 1) _
      (isUnit_iff_ne_zero.mpr det₁.1.ne)
  have val := c30rTod5_a_fixed_original_graph_is_a_true_temporal_comparison_clock_for_all_nearby_sharp_parameters
    D Q q z srcz u₀ (t n) s h₀ H₀ k M₀ hP HP k0 (param n N₁) S
    (c30rSourceMetricSym D q z) det (f1 i z Z) ((AB i z Z).1.trans (mi i))
    (floor n N₁ i z Z) tol ((ai i).trans ((AB i z Z).2 (t n) (param n N₁)).1)
    (((AB i z Z).2 s S).2.trans (bi i))
  let z' := z+h • eAxis 0
  let G := c30rGSharpFromOriginal D Q q s
  let σ := c30rTod5TrueComparisonClock u₀ c
  have Z' : c30rInsideSource H q z' := by
    change (actualAxisRepack (z+h • eAxis 0)).2∈_
    rw [actual_axisRepack_translate]
    exact srcz
  have st : G z'=G z := (c30rTrueSourceScalarFlow D Q q z srcz h s).2
  have sl : c30rHeightSlope u₀ z'=c30rHeightSlope u₀ z := c30rHeightSlopeIsStationary u₀ z h
  have F : DifferentiableAt ℝ u₀ (actualAxisRepack z').2 := by
    change DifferentiableAt ℝ u₀ (actualAxisRepack (z+h • eAxis 0)).2
    rw [actual_axisRepack_translate]
    exact diff n N₁ i z Z
  have E' : graphActualClockCovector σ z'=
      actualFillingTimeGraphConormal (c30rHeightSlope u₀ z') :=
    c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height u₀ c z' F
  have sym : ((G z)⁻¹).transpose=(G z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,c30rPhysicalSharp_symmetric D Q q s z]
  have sq : graphActualClockSquare G σ z'=stationaryGraphPressure G (c30rHeightSlope u₀) z := by
    rw [actualFilling_true_pressure_same_full_conormal_quadratic G (c30rHeightSlope u₀) z sym]
    -- The inverse square and all entries come from the same translated event.
    unfold graphActualClockSquare graphActualClockGradient
    rw [E',st,sl]
    rfl
  change u≤graphActualClockSquare G σ z'
  rw [sq]
  exact val

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_true_native_compact_sharp_room_pays_its_own_positive_rank_and_old_Killing_bounds
#print axioms EMClassification.Tod4.c30rTod5_one_late_original_height_is_one_fixed_temporal_clock_for_all_nearby_sharp_core_graphs
