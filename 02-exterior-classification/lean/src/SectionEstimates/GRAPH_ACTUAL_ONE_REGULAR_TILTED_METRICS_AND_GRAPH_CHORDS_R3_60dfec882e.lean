import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_TILTED_DIFFERENCE_QUOTIENT_CHORD_RETAINS_ONE_UNIFORM_ADMISSIBLE_PRESSURE_IN_THE_SAME_NATIVE_ROOM

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

def actualGraphJointPressureEvent (z : ℝ×ActualGraphFullJet) : ℝ×SpaceTimeModel :=
  (z.1,actualGraphNativeFullJetEvent z.2)

def actualGraphJointParameterPressure (G : ℝ→Cov2) (z : ℝ×ActualGraphFullJet) : ℝ :=
  actualGraphNativeFullJetPressure (G z.1) z.2

private theorem actualGraphJointPressureIsSmooth (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel))
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0) :
    ContDiffOn ℝ ∞ (actualGraphJointParameterPressure G) (actualGraphJointPressureEvent ⁻¹' U) := by
  let D := actualGraphJointPressureEvent ⁻¹' U
  let A := fun z : ℝ×ActualGraphFullJet=>G z.1 (actualGraphNativeFullJetEvent z.2)
  let Q := fun z=>(A z)⁻¹
  let p (i : Ix3) (z : ℝ×ActualGraphFullJet) := z.2.2.2 i
  have ev : ContDiff ℝ ∞ actualGraphJointPressureEvent :=
    contDiff_fst.prodMk (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.comp contDiff_snd)
  have a (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>A z i j) D :=
    (smooth i j).comp ev.contDiffOn (fun _ Z=>Z)
  have Qs (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>Q z i j) D :=
    actualMatrix_inverse_coefficient_contDiffOn D A a (fun z Z=>(det (actualGraphJointPressureEvent z) Z).ne) i j
  have ps (i : Ix3) : ContDiffOn ℝ ∞ (p i) D :=
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have lin : ContDiffOn ℝ ∞ (fun z=>∑ j : Ix3,Q z 0 j.succ*p j z) D :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room D (Finset.univ : Finset Ix3)
      (fun j z=>Q z 0 j.succ*p j z) (fun j _=>(Qs 0 j.succ).mul (ps j))
  have sq : ContDiffOn ℝ ∞ (fun z=>∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*p i z*p j z) D :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room D (Finset.univ : Finset Ix3)
      (fun i z=>∑ j : Ix3,Q z i.succ j.succ*p i z*p j z)
      (fun i _=>actualGraph_smooth_sum_of_native_coefficients_on_exact_room D (Finset.univ : Finset Ix3)
        (fun j z=>Q z i.succ j.succ*p i z*p j z) (fun j _=>((Qs i.succ j.succ).mul (ps i)).mul (ps j)))
  exact (((contDiffOn_const (c:=(0:ℝ))).sub (Qs 0 0)).add ((contDiffOn_const (c:=(2:ℝ))).mul lin)).sub sq

private def actualGraphTiltedReferenceConormal (p : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (1,-p)

private theorem actualGraphOwnPressureOfCentralInverse (G : ℝ→Cov2) (s : ℝ)
    (x p : SpaceModel) (t : ℝ)
    (sym : ((G s (actualAxisRepack.symm (t,x)))⁻¹).transpose=(G s (actualAxisRepack.symm (t,x)))⁻¹) :
    actualGraphJointParameterPressure G (s,x,t,p)=
      -chartB (fun _=>(G s (actualAxisRepack.symm (t,x)))⁻¹) 0
        (actualGraphTiltedReferenceConormal p) (actualGraphTiltedReferenceConormal p) := by
  let X := actualAxisRepack.symm (t,x)
  let a := actualFillingTimeGraphConormal (fun i=>p i)
  let z := actualGraphTiltedReferenceConormal p
  change stationaryGraphPressure (G s) (fun _ i=>p i) X=_
  rw [actualFilling_true_pressure_same_full_conormal_quadratic (G s) (fun _ i=>p i) X sym,
    chartB_eval]
  congr 1
  change a ⬝ᵥ ((G s X)⁻¹).mulVec a=∑ i : Ix4,∑ j : Ix4,(G s X)⁻¹ i j*(z i*z j)
  have Z (i : Ix4) : a i=z i := by refine Fin.cases rfl (fun j=>rfl) i
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Z]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 20000000 in
/-- Graphcompact uses a single closed convex chamber for all actual
first jets and their difference-quotient chords. We take the
superlevel of the exact *central inverse metric* on the bounded
slope ball, not a small ball centered at any presumed limiting
slope. The regular tilted time column pays concavity of that
superlevel. The same chamber stays strictly inside the true
admissible open jet room of every sufficiently nearby parameter. -/
theorem actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0)
    (s t : ℝ) (x : SpaceModel) (X : (s,actualAxisRepack.symm (t,x))∈U)
    (sym₀ : (G s (actualAxisRepack.symm (t,x))).transpose=G s (actualAxisRepack.symm (t,x)))
    (screen : ∀ v : SpaceTimeModel,v 0=0→
      0≤chartB (fun _=>(G s (actualAxisRepack.symm (t,x)))⁻¹) 0 v v)
    (m M : ℝ) (m₀ : 0<m) :
    ∃ (r : ℝ) (K : Set ActualGraphFullJet) (O : Opens (ℝ×ActualGraphFullJet)),0<r∧
      IsCompact K∧Convex ℝ K∧
      MapsTo actualGraphJointPressureEvent O U∧
      (∀ z∈O,0<actualGraphJointParameterPressure G z)∧
      closedBall s r×ˢK⊆O∧
      (∀ q∈closedBall s r,∀ a∈K,m/4≤actualGraphJointParameterPressure G (q,a))∧
      ∀ q∈closedBall s r,∀ y∈closedBall x r,∀ z∈closedBall t r,∀ p∈closedBall (0:SpaceModel) M,
        m≤actualGraphJointParameterPressure G (q,y,z,p)→(y,z,p)∈K := by
  let c : ℝ×(SpaceModel×ℝ) := (s,x,t)
  let event : (ℝ×(SpaceModel×ℝ))→ℝ×SpaceTimeModel :=
    fun z=>(z.1,actualAxisRepack.symm (z.2.2,z.2.1))
  have ec : Continuous event :=
    continuous_fst.prodMk (actualAxisRepack.symm.continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))
  obtain ⟨b,b₀,hb⟩ := Metric.isOpen_iff.mp (Uo.preimage ec) c X
  let b₁ := b/2
  have bb : 0<b₁ := half_pos b₀
  let P := actualGraphJointParameterPressure G
  let J := actualGraphJointPressureEvent ⁻¹' U
  have Pcont : ContinuousOn P J := (actualGraphJointPressureIsSmooth G U smooth det).continuousOn
  have Jo : IsOpen J := Uo.preimage
    (continuous_fst.prodMk (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.continuous.comp continuous_snd))
  let O : Opens (ℝ×ActualGraphFullJet) :=
    ⟨J∩P ⁻¹' Ioi (0:ℝ),Pcont.isOpen_inter_preimage Jo isOpen_Ioi⟩
  let W := closedBall s b₁×ˢ(closedBall x b₁×ˢ(closedBall t b₁×ˢclosedBall (0:SpaceModel) M))
  have WC : IsCompact W := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have WJ : W⊆J := by
    rintro ⟨q,y,h,p⟩ Q
    change event (q,y,h)∈U
    apply hb
    have S : dist q s<b := (mem_closedBall.mp Q.1).trans_lt (half_lt_self b₀)
    have Y : dist y x<b := (mem_closedBall.mp Q.2.1).trans_lt (half_lt_self b₀)
    have H : dist h t<b := (mem_closedBall.mp Q.2.2.1).trans_lt (half_lt_self b₀)
    exact mem_ball.mpr (by simpa only [c,Prod.dist_eq,max_lt_iff] using And.intro S (And.intro Y H))
  have PC := WC.uniformContinuousOn_of_continuous (Pcont.mono WJ)
  obtain ⟨δ,δ₀,hδ⟩ := Metric.uniformContinuousOn_iff.mp PC (m/4) (by positivity)
  let r := min b₁ (δ/2)
  have r₀ : 0<r := lt_min bb (half_pos δ₀)
  have rδ : r<δ := (min_le_right _ _).trans_lt (half_lt_self δ₀)
  have rb : r≤b₁ := min_le_left _ _
  let Q := (G s (actualAxisRepack.symm (t,x)))⁻¹
  let θ := actualGraphTiltedReferenceConormal
  let B := chartB (fun _=>Q) 0
  let F (p : SpaceModel) := -B (θ p) (θ p)
  have θcont : Continuous θ :=
    actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_neg)
  have Fc : Continuous F := (((map_continuous B).comp θcont).clm_apply θcont).neg
  have read (p : SpaceModel) : P (s,x,t,p)=F p :=
    actualGraphOwnPressureOfCentralInverse G s x p t (by rw [Matrix.transpose_nonsing_inv,sym₀])
  have diff (q : ℝ) (y : SpaceModel) (h : ℝ) (p : SpaceModel)
      (S : q∈closedBall s r) (Y : y∈closedBall x r) (H : h∈closedBall t r)
      (Z : p∈closedBall (0:SpaceModel) M) :
      |P (q,y,h,p)-F p|<m/4 := by
    have Qw : (q,y,h,p)∈W :=
      ⟨closedBall_subset_closedBall rb S,closedBall_subset_closedBall rb Y,closedBall_subset_closedBall rb H,Z⟩
    have pw : (s,x,t,p)∈W :=
      ⟨mem_closedBall_self bb.le,mem_closedBall_self bb.le,mem_closedBall_self bb.le,Z⟩
    have A₁ : dist q s<δ := (mem_closedBall.mp S).trans_lt rδ
    have A₂ : dist y x<δ := (mem_closedBall.mp Y).trans_lt rδ
    have A₃ : dist h t<δ := (mem_closedBall.mp H).trans_lt rδ
    have d : dist (q,y,h,p) (s,x,t,p)<δ := by
      simpa only [Prod.dist_eq,dist_self,max_lt_iff] using And.intro A₁ (And.intro A₂ (And.intro A₃ δ₀))
    rw [←read,←Real.dist_eq]
    exact hδ (q,y,h,p) Qw (s,x,t,p) pw d
  let S := closedBall (0:SpaceModel) M∩{p | m/2≤F p}
  have SC : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Fc)
  have SV : Convex ℝ S := by
    intro u U v V a b a₀ b₀ one
    constructor
    · exact convex_closedBall _ _ U.1 V.1 a₀ b₀ one
    · let e : SpaceTimeModel→L[ℝ]ℝ := axisRead 0
      have Ue : e (θ u)=1 := rfl
      have Ve : e (θ v)=1 := rfl
      have Bsym (g h : SpaceTimeModel) : B g h=B h g :=
        by
          have qsym : Q.transpose=Q := by dsimp only [Q]; rw [Matrix.transpose_nonsing_inv,sym₀]
          change chartB (fun _=>Q) 0 g h=chartB (fun _=>Q) 0 h g
          rw [chartB_eval,chartB_eval]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          have E : Q i j=Q j i := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) qsym
          rw [E]
          ring
      have line : θ (a • u+b • v)=(1-b) • θ u+b • θ v := by
        have aeq : a=1-b := by linarith only [one]
        rw [←aeq]
        apply actualAxisRepack.injective
        change actualAxisRepack (actualAxisRepack.symm (1,-(a • u+b • v)))=_
        rw [map_add,map_smul,map_smul]
        change actualAxisRepack (actualAxisRepack.symm (1,-(a • u+b • v)))=
          a • actualAxisRepack (actualAxisRepack.symm (1,-u))+
            b • actualAxisRepack (actualAxisRepack.symm (1,-v))
        simp only [actualAxisRepack.apply_symm_apply]
        apply Prod.ext
        · change (1:ℝ)=a*1+b*1
          simpa only [mul_one] using one.symm
        · change -(a • u+b • v)=a • (-u)+b • (-v)
          rw [neg_add,smul_neg,smul_neg]
      change m/2≤F (a • u+b • v)
      unfold F
      rw [line]
      exact (actualGraph_physical_normalized_conormal_chord_keeps_the_same_pressure_margin
        B e (θ u) (θ v) Bsym screen Ue Ve (m/2) b b₀ (by linarith only [one,a₀]) U.2 V.2).2
  let K := closedBall x r×ˢ(closedBall t r×ˢS)
  refine ⟨r,K,O,r₀,(isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod SC),
    (convex_closedBall _ _).prod ((convex_closedBall _ _).prod SV),fun _ Z=>Z.1,fun _ Z=>Z.2,
    ?_,?_,?_⟩
  · rintro ⟨q,y,h,p⟩ Z
    have E := diff q y h p Z.1 Z.2.1 Z.2.2.1 Z.2.2.2.1
    have C : m/2≤F p := Z.2.2.2.2
    refine ⟨WJ ⟨closedBall_subset_closedBall rb Z.1,closedBall_subset_closedBall rb Z.2.1,
      closedBall_subset_closedBall rb Z.2.2.1,Z.2.2.2.1⟩,?_⟩
    change 0<P (q,y,h,p)
    linarith only [m₀,C,(abs_lt.mp E).1]
  · rintro q Qs ⟨y,h,p⟩ Y
    have E := diff q y h p Qs Y.1 Y.2.1 Y.2.2.1
    change m/4≤P (q,y,h,p)
    have C : m/2≤F p := Y.2.2.2
    linarith only [(abs_lt.mp E).1,C]
  · intro q Qs y Y h H p Z A
    have E := diff q y h p Qs Y H Z
    refine ⟨Y,H,Z,?_⟩
    change m/2≤F p
    linarith only [A,(abs_lt.mp E).2,m₀]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
