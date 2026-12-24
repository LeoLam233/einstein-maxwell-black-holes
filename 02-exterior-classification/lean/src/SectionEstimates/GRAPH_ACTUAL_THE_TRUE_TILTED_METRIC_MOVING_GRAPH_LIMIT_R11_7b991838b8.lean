import TOD4_TOD5_GRAPH_ACTUAL_ONE_JOINT_PHYSICAL_METRIC_FAMILY_WRITES_THE_SAME_SMOOTH_TILTED_FLUX_AND_TRUE_HEIGHT_SOURCE_WITH_THEIR_JET_PARTIALS_R5
import TOD4_TOD5_GRAPH_ACTUAL_THE_VARYING_BAD_HEIGHT_ROOTS_READ_ALL_JETS_OF_THE_SAME_FIXED_TILTED_LIMIT_R3
import TOD4_GRAPH_ACTUAL_FAMILY_PHYSICAL_LINEAR_QUOTIENT_PRODUCER
import TOD4_GRAPH_ACTUAL_INDEXED_UNIFORM_FIRST_JET_FROM_TRUE_QUOTIENTS
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_ROUGH_WEAK_INPUT_R3

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem physicalFamilyUniformOnJets {E : Type*} [PseudoMetricSpace E]
    (K : Set E) (Kc : IsCompact K) (P : Set ℝ) (Pc : IsCompact P)
    (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (tP : ∀ n,t n∈P) (sP : s∈P) (f : ℝ×E→ℝ)
    (fc : ContinuousOn f (P×ˢK)) :
    ∀ ε>0,∀ᶠ n in atTop,∀ y∈K,dist (f (t n,y)) (f (s,y))<ε := by
  intro ε ε₀
  have fU := (Pc.prod Kc).uniformContinuousOn_of_continuous fc
  obtain ⟨δ,δ₀,U⟩ := Metric.uniformContinuousOn_iff.mp fU ε ε₀
  filter_upwards [ts.eventually (ball_mem_nhds s δ₀)] with n N y Y
  exact U (t n,y) ⟨tP n,Y⟩ (s,y) ⟨sP,Y⟩ (by rw [dist_prod_same_right]; exact mem_ball.mp N)

set_option maxHeartbeats 26000000 in
private theorem physicalFamilyOneSmoothMovingJet
    (F : ℝ→Ix3→ActualGraphFullJet→ℝ) (H : ℝ→ActualGraphFullJet→ℝ)
    (O : Opens ActualGraphParameterJet)
    (FC : ∀ i : Ix3,ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>F a.1 i a.2) O)
    (HC : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>H a.1 a.2) O)
    (DF : ∀ i : Ix3,ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>
      fderiv ℝ (F a.1 i) a.2) O)
    (DH : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>fderiv ℝ (H a.1) a.2) O)
    (P : Set ℝ) (Pc : IsCompact P) (t : ℕ→ℝ) (s : ℝ)
    (tP : ∀ n,t n∈P) (sP : s∈P) (ts : Tendsto t atTop (𝓝 s))
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (KO : P×ˢK⊆O)
    (V : Opens ActualGraphFullJet) (KV : K⊆V) (VO : ∀ a∈V,(s,a)∈O)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ q∈P,∀ a∈K,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F q i) a
        (0,0,endUnitAxis j)*v j)*v i)
    (E₀ : ∀ a∈V,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F s i) a
        (0,0,endUnitAxis j)*v j)*v i)
    (SY : ∀ a∈V,∀ i j : Ix3,
      fderiv ℝ (F s i) a (0,0,endUnitAxis j)=
      fderiv ℝ (F s j) a (0,0,endUnitAxis i))
    (u : ℕ→SpaceModel→ℝ) (L : NNReal) (lips : ∀ n,LipschitzWith L (u n))
    (z : SpaceModel) (R d B : ℝ) (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d)
    (uC : ∀ n,ContDiffOn ℝ 1 (u n) (ball z (d+1)))
    (hB : ∀ n x,x∈closedBall z d→|u n x|≤B)
    (J : ∀ n,MapsTo (actualGraphFullJetDisplay (u n)) (closedBall z d) K)
    (chord : ∀ n k,∀ h : ℝ,0 < |h| → |h| < R →
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ b∈Icc (0:ℝ) 1,actualGraphOriginalChord (u n) (endUnitAxis k) h x b∈K)
    (weak : ∀ n,∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
      (∫ x,stationaryGraphWeakIntegrand
        (fun x i=>F (t n) i (actualGraphFullJetDisplay (u n) x))
        (H (t n)∘actualGraphFullJetDisplay (u n)) φ x)=0) :
    let S := closedBall z (R/4)
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ ∞ w (interior S)∧
      MapsTo (actualGraphFullJetDisplay w) (interior S) K∧
      ∀ x∈interior S,
        actualGraphTiltedWrittenJetResidual
          (F s)
          (H s)
          (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0∧
        ∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 x)→
          Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) (a n)) atTop
            (𝓝 (actualGraphFullJetDisplay w x)) := by
  intro S
  let Q (q : ℝ) : Set ActualGraphFullJet := (fun a=>(q,a))⁻¹' (O : Set ActualGraphParameterJet)
  have incl (q : ℝ) :
      ContDiff ℝ ∞ (fun a : ActualGraphFullJet=>(q,a)) := contDiff_const.prodMk contDiff_id
  have qo (q : ℝ) : IsOpen (Q q) := O.isOpen.preimage (incl q).continuous
  have qK (q : ℝ) (p : q∈P) : K⊆Q q := fun a A=>KO ⟨p,A⟩
  have fS (q : ℝ) (i : Ix3) : ContDiffOn ℝ ∞ (F q i) (Q q) :=
    (FC i).comp (incl q).contDiffOn (fun _ A=>A)
  have hS (q : ℝ) : ContDiffOn ℝ ∞ (H q) (Q q) :=
    HC.comp (incl q).contDiffOn (fun _ A=>A)
  let W : Set ActualGraphParameterJet := P×ˢK
  have Wc : IsCompact W := Pc.prod Kc
  let fields : Option Ix3 → ActualGraphParameterJet→ℝ
    | none => fun a=>H a.1 a.2
    | some i => fun a=>F a.1 i a.2
  let Dfields : Option Ix3 → ActualGraphParameterJet→(ActualGraphFullJet→L[ℝ]ℝ)
    | none => fun a=>fderiv ℝ (H a.1) a.2
    | some i => fun a=>fderiv ℝ (F a.1 i) a.2
  have ff (i : Option Ix3) : ContinuousOn (fields i) W := by
    cases i with
    | none => exact HC.continuousOn.mono KO
    | some i => exact (FC i).continuousOn.mono KO
  have dd (i : Option Ix3) : ContinuousOn (Dfields i) W := by
    cases i with
    | none => exact DH.continuousOn.mono KO
    | some i => exact (DF i).continuousOn.mono KO
  choose b₁ B₁ using (fun i=>Wc.exists_bound_of_continuousOn (ff i))
  choose b₂ B₂ using (fun i=>Wc.exists_bound_of_continuousOn (dd i))
  let M := ∑ i : Option Ix3,(max (b₁ i) 0+max (b₂ i) 0)
  have M₀ : 0≤M := Finset.sum_nonneg (fun i _=>add_nonneg (le_max_right _ _) (le_max_right _ _))
  have one (i : Option Ix3) : max (b₁ i) 0+max (b₂ i) 0≤M :=
    Finset.single_le_sum (fun i _=>add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ i)
  have bF (q : ℝ) (p : q∈P) (i : Option Ix3) (a : ActualGraphFullJet) (A : a∈K) :
      |fields i (q,a)|≤M := by
    rw [←Real.norm_eq_abs]
    exact (B₁ i (q,a) ⟨p,A⟩).trans ((le_max_left _ _).trans
      ((le_add_of_nonneg_right (le_max_right _ _)).trans (one i)))
  have bD (q : ℝ) (p : q∈P) (i : Option Ix3) (a : ActualGraphFullJet) (A : a∈K) :
      ‖Dfields i (q,a)‖≤M :=
    (B₂ i (q,a) ⟨p,A⟩).trans ((le_max_left _ _).trans
      ((le_add_of_nonneg_left (le_max_right _ _)).trans (one i)))
  let D : Opens SpaceModel := ⟨ball z (d+1),isOpen_ball⟩
  have incd : closedBall z d⊆D :=
    closedBall_subset_ball (lt_add_of_pos_right d zero_lt_one)
  have smallD : S⊆closedBall z d := closedBall_subset_closedBall (by linarith only [wide,R₀])
  have Ld (n : ℕ) :
      ContinuousOn (actualGraphFullJetDisplay (u n)) (closedBall z d) :=
    (actualGraph_true_C1_continuous_display D (u n) (uC n)).mono incd
  have adj (k : Ix3) (a : ℝ) (_a₀ : 0 < |a|) (aR : |a| < R)
      (x : SpaceModel) (X : x∈closedBall z (2*R)) :
      x+a • endUnitAxis k∈closedBall z (3*R) := by
    have ax : ‖endUnitAxis k‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one k
    have xd : ‖x-z‖≤2*R := by simpa only [mem_closedBall,dist_eq_norm] using X
    rw [mem_closedBall,dist_eq_norm,show x+a • endUnitAxis k-z=(x-z)+a • endUnitAxis k by abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,ax,mul_one]
      linarith only [xd,aR])
  have quot (n : ℕ) (k : Ix3) (h : ℝ) (h₀ : 0 < |h|) (hR : |h| < R) :
      Nonempty (ActualGraphLocalLinearWeakData
        (actualGraphDifferenceQuotient (u n) (endUnitAxis k) h)
        (closedBall z (2*R)) ell (M+(L:ℝ)*M)) := by
    have I (i : Ix3) : IntegrableOn (fun x=>F (t n) i (actualGraphFullJetDisplay (u n) x))
        (closedBall z d) volume :=
      (((fS (t n) i).continuousOn.comp (Ld n) (fun _ X=>qK _ (tP n) (J n X))).integrableOn_compact
        (isCompact_closedBall _ _))
    have I' : IntegrableOn ((H (t n))∘actualGraphFullJetDisplay (u n)) (closedBall z d) volume :=
      ((hS (t n)).continuousOn.comp (Ld n) (fun _ X=>qK _ (tP n) (J n X))).integrableOn_compact
        (isCompact_closedBall _ _)
    let A : Ix3→ActualGraphFullJet→ℝ := F (t n)
    let B : ActualGraphFullJet→ℝ := H (t n)
    let Jn := actualGraphFullJetDisplay (u n)
    have In : K⊆Q (t n) := qK (t n) (tP n)
    have Open : IsOpen (Q (t n)) := qo (t n)
    have Ad (i : Ix3) (a : ActualGraphFullJet) (X : a∈K) : DifferentiableAt ℝ (A i) a :=
      ((fS (t n) i).contDiffAt (Open.mem_nhds (In X))).differentiableAt (by simp)
    have AD (i : Ix3) : ContinuousOn (fderiv ℝ (A i)) K :=
      ((fS (t n) i).fderiv_of_isOpen Open (m:=∞) (by simp)).continuousOn.mono In
    have Bd (a : ActualGraphFullJet) (X : a∈K) : DifferentiableAt ℝ B a :=
      ((hS (t n)).contDiffAt (Open.mem_nhds (In X))).differentiableAt (by simp)
    have BD : ContinuousOn (fderiv ℝ B) K :=
      ((hS (t n)).fderiv_of_isOpen Open (m:=∞) (by simp)).continuousOn.mono In
    have AP (i : Ix3) (a : ActualGraphFullJet) (X : a∈K) :
        ‖fderiv ℝ (A i) a‖≤M := bD (t n) (tP n) (some i) a X
    have BP (a : ActualGraphFullJet) (X : a∈K) :
        ‖fderiv ℝ B a‖≤M := bD (t n) (tP n) none a X
    have contain : closedBall z (2*R)⊆closedBall z (3*R) :=
      closedBall_subset_closedBall (by linarith only [R₀])
    have rough (φ : SpaceModel→ℝ) (L' : NNReal) (Lip : LipschitzWith L' φ)
        (supp : tsupport φ⊆closedBall z (3*R)) :
        Integrable (stationaryGraphWeakIntegrand (fun x i=>A i (Jn x)) (B∘Jn) φ) volume ∧
          (∫ x,stationaryGraphWeakIntegrand (fun x i=>A i (Jn x)) (B∘Jn) φ x)=0 :=
      actualGraph_compact_weak_rough_input (fun x i=>A i (Jn x)) (B∘Jn)
        z (3*R) d wide I I' (weak n) φ L' Lip supp
    exact actualGraph_same_source_produces_prescribed_uniform_linear_quotients
      A B K M M₀ ell Ad AD Bd BD AP BP (E (t n) (tP n))
      (u n) L (lips n) (closedBall z (3*R)) (closedBall z (2*R)) contain R
      adj (chord n) rough k h h₀ hR
  have price₀ : 0≤M+(L:ℝ)*M := add_nonneg M₀ (mul_nonneg L.coe_nonneg M₀)
  obtain ⟨α,C,α₀,α₁,C₀,der⟩ := actualGraph_same_indexed_uniform_first_jet_without_hessian_budget
    u L lips z R ell (M+(L:ℝ)*M) R R₀ R₁ ell₀ price₀ R₀ quot
  let C' := max C (max B (L:ℝ))
  have CC : C≤C' := le_max_left _ _
  have hD (n : ℕ) (i : Ix3) :
      ActualGraphLocalScalarHolderBound S α C' (chartDirectional (endUnitAxis i) (u n)) := by
    have A : S⊆ball z (R/2) := closedBall_subset_ball (by linarith only [R₀])
    exact ⟨fun x X=>((der n i).1 x (A X)).trans CC,
      fun x X y Y=>((der n i).2 x (A X) y (A Y)).trans
        (mul_le_mul_of_nonneg_right CC (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hu (n : ℕ) : ActualGraphLocalScalarHolderBound S α C' (u n) := by
    refine ⟨fun x X=>(hB n x (smallD X)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
    intro x X y Y
    have cap : ‖x-y‖≤1 := by
      have T := dist_triangle x z y
      rw [dist_comm z y] at T
      rw [←dist_eq_norm]
      exact T.trans (by linarith only [R₁,mem_closedBall.mp X,mem_closedBall.mp Y])
    have grow : ‖x-y‖≤‖x-y‖^α := by
      by_cases E : ‖x-y‖=0
      · rw [E,Real.zero_rpow α₀.ne']
      · have G := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm E))
          cap α₁.le
        rwa [Real.rpow_one] at G
    have lip := (lips n).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at lip
    exact lip.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) grow
      (norm_nonneg _) (C₀.trans CC))
  let Ω : Opens SpaceModel := ⟨interior S,isOpen_interior⟩
  let Fₙ (n : ℕ) : Ix3→ActualGraphFullJet→ℝ := F (t n)
  let Hₙ (n : ℕ) : ActualGraphFullJet→ℝ := H (t n)
  let F₀ : Ix3→ActualGraphFullJet→ℝ := F s
  let H₀ : ActualGraphFullJet→ℝ := H s
  have mapJ (n : ℕ) : MapsTo (actualGraphFullJetDisplay (u n)) (interior S) K :=
    (J n).mono_left (interior_subset.trans smallD)
  have cf (n : ℕ) (i : Ix3) : ContinuousOn (Fₙ n i) K :=
    (fS (t n) i).continuousOn.mono (qK (t n) (tP n))
  have ch (n : ℕ) : ContinuousOn (Hₙ n) K :=
    (hS (t n)).continuousOn.mono (qK (t n) (tP n))
  have VQ : (V : Set ActualGraphFullJet)⊆Q s := VO
  have sf (i : Ix3) : ContDiffOn ℝ ∞ (F₀ i) V := (fS s i).mono VQ
  have sh : ContDiffOn ℝ ∞ H₀ V := (hS s).mono VQ
  have bf (n : ℕ) (i : Ix3) (x : ActualGraphFullJet) (X : x∈K) :
      |Fₙ n i x|≤M := bF (t n) (tP n) (some i) x X
  have bh (n : ℕ) (x : ActualGraphFullJet) (X : x∈K) :
      |Hₙ n x|≤M := bF (t n) (tP n) none x X
  have limf (i : Ix3) (ε : ℝ) (e₀ : 0<ε) :
      ∀ᶠ n in atTop,∀ x∈K,dist (Fₙ n i x) (F₀ i x)<ε :=
    physicalFamilyUniformOnJets K Kc P Pc t s ts tP sP (fields (some i)) (ff (some i)) ε e₀
  have limh (ε : ℝ) (e₀ : 0<ε) :
      ∀ᶠ n in atTop,∀ x∈K,dist (Hₙ n x) (H₀ x)<ε :=
    physicalFamilyUniformOnJets K Kc P Pc t s ts tP sP (fields none) (ff none) ε e₀
  have inner : interior S⊆ball z d :=
    interior_subset.trans (closedBall_subset_ball (by linarith only [wide,R₀]))
  have wlaw (n : ℕ) (φ : SpaceModel→ℝ) (Φ : SmoothLocalTest Ω φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun x j=>Fₙ n j (actualGraphFullJetDisplay (u n) x))
        (fun x=>Hₙ n (actualGraphFullJetDisplay (u n) x)) φ x)=0 :=
    weak n φ Φ.1 (Φ.2.2.trans inner)
  have R0 : ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ ∞ w Ω∧
      MapsTo (actualGraphFullJetDisplay w) Ω K∧
      ∀ x∈Ω,Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) x) atTop
        (𝓝 (actualGraphFullJetDisplay w x))∧
        actualGraphTiltedWrittenJetResidual F₀ H₀ (actualGraphFullJetDisplay w x)
          (graphCoreHessian w x)=0 :=
    actualGraph_same_original_tilted_exhaustion_and_its_weak_equations_produce_one_smooth_limit_and_actual_jet
      S (isCompact_closedBall _ _) D (smallD.trans incd) α C' α₀ (C₀.trans CC) u uC hu hD
      (O := (V : Set ActualGraphFullJet)) (K := K) V.isOpen Kc.isClosed KV mapJ
      Fₙ Hₙ F₀ H₀ cf ch sf sh M M₀ bf bh limf limh ell ell₀ E₀ SY wlaw
  obtain ⟨r,w,rr,wS,JK,DJ⟩ := R0
  refine ⟨r,w,rr,wS,JK,fun x X=>⟨(DJ x X).2,?_⟩⟩
  intro a A
  exact actualGraph_all_same_tilted_full_jets_can_be_read_at_their_actual_changing_lapse_roots
    S α C' α₀ (u∘r) (fun n=>hu (r n)) (fun n=>hD (r n)) a x (interior_subset X) w A
    ((A.eventually (isOpen_interior.eventually_mem X)).mono (fun _ Y=>interior_subset Y)) (DJ x X).1

set_option maxHeartbeats 26000000 in
/-- Actual graphcompact on one common tilted room. The coefficients,
their first derivatives, and the two graph terms that are passed
to the limit are exactly those of a single smooth physical
metric family. Compactness of this family and its admissible
chords, not a hypothesis giving a bound on the second derivatives
of the graph family, supplies the common Holder exponent. The
limiting graph and every moving height-and-slope reading use the
same subsequence on a ball with a buffer. -/
theorem actualGraph_the_same_tilted_physical_metrics_and_their_actual_weak_graphs_produce_one_smooth_limit_with_every_moving_first_jet
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(G z.1 z.2).det<0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)
    (P : Set ℝ) (Pc : IsCompact P) (t : ℕ→ℝ) (s : ℝ)
    (tP : ∀ n,t n∈P) (sP : s∈P) (ts : Tendsto t atTop (𝓝 s))
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (KO : P×ˢK⊆O)
    (V : Opens ActualGraphFullJet) (KV : K⊆V) (VO : ∀ a∈V,(s,a)∈O)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ q∈P,∀ a∈K,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux (G q) i.succ) a
        (0,0,endUnitAxis j)*v j)*v i)
    (E₀ : ∀ a∈V,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) i.succ) a
        (0,0,endUnitAxis j)*v j)*v i)
    (SY : ∀ a∈V,∀ i j : Ix3,
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) i.succ) a (0,0,endUnitAxis j)=
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) j.succ) a (0,0,endUnitAxis i))
    (u : ℕ→SpaceModel→ℝ) (L : NNReal) (lips : ∀ n,LipschitzWith L (u n))
    (z : SpaceModel) (R d B : ℝ) (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d)
    (uC : ∀ n,ContDiffOn ℝ 1 (u n) (ball z (d+1)))
    (hB : ∀ n x,x∈closedBall z d→|u n x|≤B)
    (J : ∀ n,MapsTo (actualGraphFullJetDisplay (u n)) (closedBall z d) K)
    (chord : ∀ n k,∀ h : ℝ,0 < |h| → |h| < R →
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ b∈Icc (0:ℝ) 1,actualGraphOriginalChord (u n) (endUnitAxis k) h x b∈K)
    (weak : ∀ n,∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
      (∫ x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux (G (t n)) i.succ (actualGraphFullJetDisplay (u n) x))
        (actualGraphVerticalOriginalLowerSource (G (t n))∘actualGraphFullJetDisplay (u n)) φ x)=0) :
    let S := closedBall z (R/4)
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ ∞ w (interior S)∧
      MapsTo (actualGraphFullJetDisplay w) (interior S) K∧
      ∀ x∈interior S,
        actualGraphTiltedWrittenJetResidual
          (fun i : Ix3=>actualGraphVerticalFrozenJetFlux (G s) i.succ)
          (actualGraphVerticalOriginalLowerSource (G s))
          (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0∧
        ∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 x)→
          Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) (a n)) atTop
            (𝓝 (actualGraphFullJetDisplay w x)) := by
  let F (q : ℝ) (i : Ix3) : ActualGraphFullJet→ℝ :=
    actualGraphVerticalFrozenJetFlux (G q) i.succ
  let H (q : ℝ) : ActualGraphFullJet→ℝ := actualGraphVerticalOriginalLowerSource (G q)
  obtain ⟨FC,HC,DF,DH⟩ :=
    actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
      G U O gS gN EV press
  have cf (i : Ix3) : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>F a.1 i a.2) O :=
    FC i.succ
  have ch : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>H a.1 a.2) O := HC
  have df (i : Ix3) : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>
      fderiv ℝ (F a.1 i) a.2) O := DF i.succ
  have dh : ContDiffOn ℝ ∞ (fun a : ActualGraphParameterJet=>
      fderiv ℝ (H a.1) a.2) O := DH
  exact physicalFamilyOneSmoothMovingJet F H O cf ch df dh P Pc t s tP sP ts K Kc KO V KV VO
    ell ell₀ E E₀ SY u L lips z R d B R₀ R₁ wide uC hB J chord weak

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_tilted_physical_metrics_and_their_actual_weak_graphs_produce_one_smooth_limit_with_every_moving_first_jet
