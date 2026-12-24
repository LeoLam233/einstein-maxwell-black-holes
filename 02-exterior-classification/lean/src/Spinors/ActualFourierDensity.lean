import integration_tod3.SpinActualTorusFourierModes

/-! Completeness of the actual real Fourier tests, proved by transporting
the audited complex multivariate torus basis through the precise
measure-preserving ordered cube quotient, then applying the surjective
real-part map. No smooth density nor comparison theorem is assumed. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

abbrev physicalTorusHaar : Measure ActualUnitTorus := Measure.pi fun _ : Fin 3=>AddCircle.haarAddCircle

theorem physicalTorusHaar_eq_volume : physicalTorusHaar=(volume : Measure ActualUnitTorus) := by
  change Measure.pi (fun _ : Fin 3=>(AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin 3=>(volume : Measure UnitAddCircle))
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]

theorem unitPhysicalCubeTorus_haar :
    MeasurePreserving unitPhysicalCubeTorus (actualCubePeriodMeasure 1) physicalTorusHaar := by
  rw [physicalTorusHaar_eq_volume]
  exact unitPhysicalCubeTorus_measurePreserving

theorem unitPhysicalTorusCube_haar :
    MeasurePreserving unitPhysicalTorusCube physicalTorusHaar (actualCubePeriodMeasure 1) := by
  rw [physicalTorusHaar_eq_volume]
  exact unitPhysicalTorusCube_measurePreserving

abbrev ComplexTorusL2 := Lp ℂ 2 physicalTorusHaar
abbrev ComplexUnitCubeL2 := Lp ℂ 2 (actualCubePeriodMeasure 1)

def exactComplexTorusPull : ComplexTorusL2→L[ℝ] ComplexUnitCubeL2 :=
  LinearMap.mkContinuous (Lp.compMeasurePreservingₗ ℝ unitPhysicalCubeTorus unitPhysicalCubeTorus_haar) 1
    (fun (v : ComplexTorusL2)=>by
      change ‖Lp.compMeasurePreserving unitPhysicalCubeTorus unitPhysicalCubeTorus_haar v‖≤(1:ℝ)*‖v‖
      rw [Lp.norm_compMeasurePreserving,one_mul])

def exactRealPartTorusPull : ComplexTorusL2→L[ℝ] PeriodCellScalar 1 :=
  (Complex.reCLM.compLpL 2 (actualCubePeriodMeasure 1)).comp exactComplexTorusPull

theorem exactRealPartTorusPull_ae (v : ComplexTorusL2) :
    exactRealPartTorusPull v =ᵐ[actualCubePeriodMeasure 1] fun x=>(v (unitPhysicalCubeTorus x)).re := by
  have a := Complex.reCLM.coeFn_compLpL (exactComplexTorusPull v)
  have b := Lp.coeFn_compMeasurePreserving v unitPhysicalCubeTorus_haar
  exact a.trans (b.mono (fun _ h=>congrArg Complex.re h))

theorem exactRealPartTorusPull_surjective : Surjective exactRealPartTorusPull := by
  let m := Complex.ofRealCLM.compLpL 2 physicalTorusHaar
  intro f
  let g := Lp.compMeasurePreserving unitPhysicalTorusCube unitPhysicalTorusCube_haar f
  refine ⟨m g,Lp.ext ?_⟩
  have r := exactRealPartTorusPull_ae (m g)
  have o := unitPhysicalCubeTorus_haar.quasiMeasurePreserving.ae (Complex.ofRealCLM.coeFn_compLpL g)
  have p := unitPhysicalCubeTorus_haar.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving f unitPhysicalTorusCube_haar)
  have Q : MeasurableSet (cubeCell 0 0 0 1) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  filter_upwards [r,o,p,ae_restrict_mem (μ:=cubeLebesgue) Q] with x hx ho hp hQ
  change (m g (unitPhysicalCubeTorus x))=↑(g (unitPhysicalCubeTorus x)) at ho
  change g (unitPhysicalCubeTorus x)=f (unitPhysicalTorusCube (unitPhysicalCubeTorus x)) at hp
  rw [hx,ho,Complex.ofReal_re,hp,unitPhysicalCubeTorus_leftInvOn hQ]

def actualRealFourierLp (n : PeriodFrequency) (b : Bool) : PeriodCellScalar 1 :=
  actualPeriodScalar 1 (actualRealCubeMode n b) (actualRealCubeMode_smooth n b)

theorem actualRealFourierLp_ae (n : PeriodFrequency) (b : Bool) :
    actualRealFourierLp n b =ᵐ[actualCubePeriodMeasure 1] actualRealCubeMode n b :=
  MemLp.coeFn_toLp (actualCell_continuous_memLp 1 _ (actualRealCubeMode_smooth n b).continuous)

theorem exactRealPartTorusPull_scaled_mode (n : PeriodFrequency) (c : ℂ) :
    exactRealPartTorusPull (c•UnitAddTorus.mFourierLp 2 n)=
      c.re•actualRealFourierLp n false-c.im•actualRealFourierLp n true := by
  let μ := actualCubePeriodMeasure 1
  let m : ComplexTorusL2 := UnitAddTorus.mFourierLp 2 n
  let r := actualRealFourierLp n false
  let s := actualRealFourierLp n true
  apply Lp.ext
  have ee := unitPhysicalCubeTorus_haar.quasiMeasurePreserving.ae (UnitAddTorus.coeFn_mFourierLp 2 n)
  have sm := unitPhysicalCubeTorus_haar.quasiMeasurePreserving.ae (Lp.coeFn_smul c m)
  filter_upwards [ee,sm,exactRealPartTorusPull_ae (c•m),Lp.coeFn_sub (c.re•r) (c.im•s),
    Lp.coeFn_smul c.re r,Lp.coeFn_smul c.im s,actualRealFourierLp_ae n false,actualRealFourierLp_ae n true] with
    x he hm hc hd hr hs h₀ h₁
  change m (unitPhysicalCubeTorus x)=UnitAddTorus.mFourier n (unitPhysicalCubeTorus x) at he
  change (c•m) (unitPhysicalCubeTorus x)=c*m (unitPhysicalCubeTorus x) at hm
  rw [hc,hm,he,Complex.mul_re,actualCubeFourier_re,actualCubeFourier_im]
  change _=(c.re•r-c.im•s) x
  rw [hd]
  change _=(c.re•r) x-(c.im•s) x
  rw [hr,hs]
  change _=c.re*r x-c.im*s x
  rw [h₀,h₁,mul_comm c.im]

def actualRealFourierSpan : Submodule ℝ (PeriodCellScalar 1) :=
  Submodule.span ℝ (range (fun p : PeriodFrequency×Bool=>actualRealFourierLp p.1 p.2))

theorem actualRealFourierSpan_dense : actualRealFourierSpan.topologicalClosure=⊤ := by
  let S := Submodule.span ℂ (range (UnitAddTorus.mFourierLp (d:=Fin 3) 2))
  let R := actualRealFourierSpan
  have mR (n : PeriodFrequency) (b : Bool) : actualRealFourierLp n b∈R :=
    Submodule.subset_span ⟨(n,b),rfl⟩
  have e (v : ComplexTorusL2) (hv : v∈S) : ∀ c : ℂ,exactRealPartTorusPull (c•v)∈R := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n,rfl⟩ := hv
      intro c
      rw [exactRealPartTorusPull_scaled_mode]
      exact R.sub_mem (R.smul_mem _ (mR n false)) (R.smul_mem _ (mR n true))
    | zero => intro c; simp
    | add v w _ _ V W =>
      intro c
      rw [smul_add,map_add]
      exact R.add_mem (V c) (W c)
    | smul a v _ V =>
      intro c
      rw [smul_smul]
      exact V (c*a)
  have H : (S : Set ComplexTorusL2)⊆exactRealPartTorusPull ⁻¹' (R.topologicalClosure : Set (PeriodCellScalar 1)) := by
    intro v hv
    have h := R.le_topologicalClosure (e v hv 1)
    change exactRealPartTorusPull v∈R.topologicalClosure
    simpa only [one_smul] using h
  have hs : IsClosed (exactRealPartTorusPull ⁻¹' (R.topologicalClosure : Set (PeriodCellScalar 1))) :=
    R.isClosed_topologicalClosure.preimage exactRealPartTorusPull.continuous
  have hd : S.topologicalClosure=⊤ := UnitAddTorus.span_mFourierLp_closure_eq_top ENNReal.ofNat_ne_top
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := exactRealPartTorusPull_surjective v
  have hh : x∈closure (S : Set ComplexTorusL2) := by
    change x∈S.topologicalClosure
    rw [hd]
    trivial
  exact closure_minimal H hs hh

#print axioms exactRealPartTorusPull_surjective
#print axioms exactRealPartTorusPull_scaled_mode
#print axioms actualRealFourierSpan_dense
end
end EMClassification.Tod3.SpinWeak
