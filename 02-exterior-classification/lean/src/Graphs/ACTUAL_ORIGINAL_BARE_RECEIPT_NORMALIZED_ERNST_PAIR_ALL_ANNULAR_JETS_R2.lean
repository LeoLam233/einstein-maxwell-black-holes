import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_COMPLEX_ERNST_SMOOTH_ON_FAR_END
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_ERNST_U_MAXWELL_ALL_ORIGINAL_CARTESIAN_WORDS_R3
import TOD4_GRAPH_ACTUAL_OUTER_SAME_NORMALIZED_COMPLEX_MONOPOLE_LOG_UNIFORM_JETS_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The whole joint physical (rU,rΦ) family obtained by centering
and scaling the single original harmonic end has uniform genuine
Fréchet jets on the common ball, without a separately supplied cloud
of directional input estimates. -/
theorem actualOuter_bare_original_receipt_joint_annular_Ernst_pair_uniform_jets
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (N : ℕ) :
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let U := actualWeakErnstU (fun x=>C.ernst ψ (restTimeWrittenSlice τ x))
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    ∃ T≥2,∃ c≥1,∀ x : SpaceModel,T<‖x‖→
      let A := fun y=>(‖x‖:ℂ)*U (actualGraphOuterDilation x (‖x‖/4) y)
      let B := fun y=>(‖x‖:ℂ)*Φ (actualGraphOuterDilation x (‖x‖/4) y)
      let P := fun y=>(A y,B y)
      ContDiffOn ℝ ∞ P (ball (0:SpaceModel) 2) ∧
      ∀ y∈ball (0:SpaceModel) 2,∀ j,1≤j→j≤N→‖iteratedFDeriv ℝ j P y‖≤c^j := by
  intro C ψ U Φ
  let s := max D.cutRadius 0+1
  have sC : D.cutRadius<s := (le_max_left _ _).trans_lt (lt_add_one _)
  have s0 : 0<s := (le_max_right _ _).trans_lt (lt_add_one _)
  let e := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
  let b := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
  let β : ℂ := (e:ℂ)-Complex.I*(b:ℂ)
  obtain ⟨uR,ui,pR,pi⟩ := actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders H τ D s sC s0
  obtain ⟨su,sp⟩ := actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end H τ D
  have uimag : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun z=>(U z).im-restActualPureMonopole (D.sameADMMass:ℂ).im z)) (I.length+2) := by
    simpa only [Complex.ofReal_im,restActualPureMonopole,zero_mul,sub_zero] using ui
  obtain ⟨Tu,Tu2,Cu,Cu1,JU⟩ := actualOuter_same_normalized_complex_log_monopoles_have_uniform_Frechet_jets
    U (D.sameADMMass:ℂ) D.productRadius N su uR uimag
  have re : β.re=e := by simp [β]
  have im : β.im= -b := by simp [β]
  obtain ⟨Tp,Tp2,Cp,Cp1,JP⟩ := actualOuter_same_normalized_complex_log_monopoles_have_uniform_Frechet_jets
    Φ β D.productRadius N sp (re.symm ▸ pR) (im.symm ▸ pi)
  let T := max Tu Tp
  let c := max Cu Cp
  refine ⟨T,Tu2.trans (le_max_left _ _),c,Cu1.trans (le_max_left _ _),?_⟩
  intro x X A B P
  obtain ⟨AS,AJ⟩ := JU x ((le_max_left _ _).trans_lt X)
  obtain ⟨BS,BJ⟩ := JP x ((le_max_right _ _).trans_lt X)
  refine ⟨AS.prodMk BS,fun y Y j j1 jN=>?_⟩
  exact actualOuter_uniform_native_pair_jet_budget A B y j (c^j)
    (AS.contDiffAt (isOpen_ball.mem_nhds Y)) (BS.contDiffAt (isOpen_ball.mem_nhds Y))
    ((AJ y Y j j1 jN).trans (pow_le_pow_left₀ (zero_le_one.trans Cu1) (le_max_left _ _) j))
    ((BJ y Y j j1 jN).trans (pow_le_pow_left₀ (zero_le_one.trans Cp1) (le_max_right _ _) j))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_bare_original_receipt_joint_annular_Ernst_pair_uniform_jets
