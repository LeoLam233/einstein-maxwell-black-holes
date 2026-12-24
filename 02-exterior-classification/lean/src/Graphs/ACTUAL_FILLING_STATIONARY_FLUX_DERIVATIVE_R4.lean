import TOD4_GRAPH_MEAN_CURVATURE_R8
import TOD4_MAXIMAL_GRAPH_SYMBOL_R8

/-! Full directional derivative of the actual stationary graph
flux, retaining the output slot i while varying an arbitrary
spatial covector. The same signed pressure controls the root. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology BigOperators
noncomputable section

def actualFillingGraphDirectionalSlope (p a : SpaceModel) (r : ℝ) : GraphSlopeField :=
  fun _ i=>p i+r*a i

theorem actualFilling_stationary_graph_pressure_ray
    (G : Cov2) (x : SpaceTimeModel) (p a : SpaceModel)
    (sym : ((G x)⁻¹).transpose=(G x)⁻¹) (t : ℝ) :
    let Q := (G x)⁻¹
    let b := fun i : Ix3 => (∑ j : Ix3,Q i.succ j.succ*p j)-Q i.succ 0
    let P := stationaryGraphPressure G (fun _ i=>p i) x
    stationaryGraphPressure G (actualFillingGraphDirectionalSlope p a t) x=
      P-2*t*(∑ i : Ix3,b i*a i)-t^2*(∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*a i*a j) := by
  intro Q b P
  have sy (i j : Ix4) : Q i j=Q j i := (congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) sym).symm
  change (0-Q 0 0+2*(∑ i : Ix3,Q 0 i.succ*(p i+t*a i))-
    (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*(p i+t*a i)*(p j+t*a j)))=_
  have R :
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*(p i+t*a i)*(p j+t*a j))=
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p i*p j)+
        2*t*(∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p j*a i)+
        t^2*(∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*a i*a j) := by
    have W :
        (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p i*a j)=
          ∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p j*a i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [sy j.succ i.succ]
    have B (i j : Ix3) :
        Q i.succ j.succ*(p i+t*a i)*(p j+t*a j)=
        Q i.succ j.succ*p i*p j+t*(Q i.succ j.succ*p i*a j)+
          t*(Q i.succ j.succ*p j*a i)+t^2*(Q i.succ j.succ*a i*a j) := by ring
    simp only [B,Finset.sum_add_distrib,←Finset.mul_sum,W]
    ring
  rw [R]
  unfold P stationaryGraphPressure b
  simp only [zero_sub]
  simp_rw [mul_add,Finset.sum_add_distrib]
  have C :
      (∑ i : Ix3,((∑ j : Ix3,Q i.succ j.succ*p j)-Q i.succ 0)*a i)=
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p j*a i)-(∑ i : Ix3,Q 0 i.succ*a i) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,sy (Fin.succ _) 0]
  have A : (∑ i : Ix3,Q 0 i.succ*(t*a i))=t*∑ i : Ix3,Q 0 i.succ*a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [A,C]
  ring

theorem actualFilling_stationary_graph_flux_physical_derivative
    (G : Cov2) (x : SpaceTimeModel) (p a : SpaceModel) (i : Ix3)
    (neg : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹)
    (P₀ : 0<stationaryGraphPressure G (fun _ i=>p i) x) :
    let Q := (G x)⁻¹
    let b := fun i : Ix3 => (∑ j : Ix3,Q i.succ j.succ*p j)-Q i.succ 0
    let P := stationaryGraphPressure G (fun _ i=>p i) x
    HasDerivAt (fun t=>stationaryGraphSpatialFlux G (actualFillingGraphDirectionalSlope p a t) x i)
      (Real.sqrt (-(G x).det)/Real.sqrt P*
        ∑ j : Ix3,(Q i.succ j.succ+b i*b j/P)*a j) 0 := by
  intro Q b P
  let m := Real.sqrt (-(G x).det)
  let c := ∑ j : Ix3,b j*a j
  let v := ∑ j : Ix3,Q i.succ j.succ*a j
  let n := ∑ k : Ix3,∑ j : Ix3,Q k.succ j.succ*a k*a j
  let F := fun t : ℝ=>P-(2*c)*t-n*t^2
  have D : HasDerivAt F (-(2*c)) 0 := by
    have t : HasDerivAt (fun s : ℝ=>s) 1 0 := hasDerivAt_id _
    have h := ((hasDerivAt_const (0:ℝ) P).sub (t.const_mul (2*c))).sub ((t.pow 2).const_mul n)
    convert h using 1
    simp
  have f0 : F 0=P := by simp [F]
  have root₀ : Real.sqrt P≠0 := (Real.sqrt_pos.mpr P₀).ne'
  have R : HasDerivAt (fun t=>Real.sqrt (F t)) ((-c)/Real.sqrt P) 0 := by
    have J := (Real.hasDerivAt_sqrt (show F 0≠0 by rw [f0]; exact P₀.ne')).comp 0 D
    change HasDerivAt (fun t=>Real.sqrt (F t)) ((1/(2*Real.sqrt (F 0)))* -(2*c)) 0 at J
    rw [f0] at J
    convert J using 1
    field_simp [root₀]
  have U : HasDerivAt (fun t : ℝ=>m*(b i+t*v)) (m*v) 0 := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add (b i)).const_mul m
  have T := U.div R (show Real.sqrt (F 0)≠0 by rwa [f0])
  have read : (fun t=>stationaryGraphSpatialFlux G (actualFillingGraphDirectionalSlope p a t) x i)=
      (fun t=>m*(b i+t*v)/Real.sqrt (F t)) := by
    funext t
    rw [stationaryGraphFlux_original_formula G _ x i neg]
    have H := actualFilling_stationary_graph_pressure_ray G x p a sym t
    rw [show stationaryGraphPressure G (actualFillingGraphDirectionalSlope p a t) x=F t by
      change _=P-(2*c)*t-n*t^2
      rw [H]
      dsimp only [c,n]
      ring]
    change m*((∑ j : Ix3,Q i.succ j.succ*(p j+t*a j))-Q i.succ 0)/Real.sqrt (F t)=_
    have E : (∑ j : Ix3,Q i.succ j.succ*(p j+t*a j))=
        (∑ j : Ix3,Q i.succ j.succ*p j)+t*v := by
      dsimp only [v]
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [E]
    dsimp only [b]
    ring
  rw [read]
  have E :
      (∑ j : Ix3,(Q i.succ j.succ+b i*b j/P)*a j)=v+b i*c/P := by
    dsimp only [v,c]
    simp only [add_mul,Finset.sum_add_distrib]
    congr 1
    rw [show b i*(∑ j : Ix3,b j*a j)/P=(b i/P)*(∑ j : Ix3,b j*a j) by ring,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [E]
  convert T using 1
  rw [f0]
  simp only [zero_mul,add_zero]
  let r := Real.sqrt P
  change m/r*(v+b i*c/P)=(m*v*r-m*b i*((-c)/r))/r^2
  have sq : r^2=P := Real.sq_sqrt P₀.le
  have r0 : r≠0 := root₀
  rw [←sq]
  field_simp [r0]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_stationary_graph_pressure_ray
#print axioms EMClassification.Tod4.actualFilling_stationary_graph_flux_physical_derivative
