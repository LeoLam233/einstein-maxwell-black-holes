import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_R3
import TOD4_DEGENERATE_END_ACTUAL_SAME_LIMIT_COMPOUND_FIRST_JET_R2

/-! Closure of the actual three electrovac equations under
true native jets. This consumes the Christoffel jets of the
same physical metrics, and the derivative of the star of
the same pair of metric and Faraday fields. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_same_true_Ricci_passes_with_connection_jets
    (g : ℕ→Cov2) (G : Cov2) (x : SpaceTimeModel)
    (Γ : ∀ a i j,Tendsto (fun n=>christoffel (g n) x a i j) atTop (𝓝 (christoffel G x a i j)))
    (D : ∀ a i j k,Tendsto (fun n=>chartPartial (fun y=>christoffel (g n) y a i j) x k)
      atTop (𝓝 (chartPartial (fun y=>christoffel G y a i j) x k))) (i j : Ix4) :
    Tendsto (fun n=>ricci (g n) x i j) atTop (𝓝 (ricci G x i j)) := by
  unfold ricci
  exact tendsto_finsetSum _ (fun k _=>((D k i j k).sub (D k i k j)).add
    (tendsto_finsetSum _ (fun l _=>((Γ k k l).mul (Γ l i j)).sub ((Γ k j l).mul (Γ l i k)))))

theorem actualNH_same_true_stress_passes_with_original_raised_slots
    (g F : ℕ→Cov2) (G B : Cov2) (x : SpaceTimeModel)
    (r : ∀ i j,Tendsto (fun n=>g n x i j) atTop (𝓝 (G x i j)))
    (q : ∀ i j,Tendsto (fun n=>((g n x)⁻¹) i j) atTop (𝓝 (((G x)⁻¹) i j)))
    (b : ∀ i j,Tendsto (fun n=>F n x i j) atTop (𝓝 (B x i j))) (i j : Ix4) :
    Tendsto (fun n=>emStress (g n) (F n) x i j) atTop (𝓝 (emStress G B x i j)) := by
  have raise (a b' : Ix4) : Tendsto (fun n=>raiseTwo (g n) (F n) x a b') atTop
      (𝓝 (raiseTwo G B x a b')) := by
    unfold raiseTwo
    exact tendsto_finsetSum _ (fun u _=>
      tendsto_finsetSum _ (fun v _=>((q a u).mul (q b' v)).mul (b u v)))
  unfold emStress
  exact (tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun c _=>
    ((b i a).mul (q a c)).mul (b j c)))).sub
    (((r i j).div_const (4:ℝ)).mul
      (tendsto_finsetSum _ (fun a _=>tendsto_finsetSum _ (fun c _=>(b a c).mul (raise a c)))))

theorem actualNH_same_original_Einstein_Maxwell_closes_through_physical_jet_limits
    (g F : ℕ→Cov2) (G B : Cov2) (x : SpaceTimeModel)
    (Γ : ∀ a i j,Tendsto (fun n=>christoffel (g n) x a i j) atTop (𝓝 (christoffel G x a i j)))
    (D : ∀ a i j k,Tendsto (fun n=>chartPartial (fun y=>christoffel (g n) y a i j) x k)
      atTop (𝓝 (chartPartial (fun y=>christoffel G y a i j) x k)))
    (r : ∀ i j,Tendsto (fun n=>g n x i j) atTop (𝓝 (G x i j)))
    (q : ∀ i j,Tendsto (fun n=>((g n x)⁻¹) i j) atTop (𝓝 (((G x)⁻¹) i j)))
    (b : ∀ i j,Tendsto (fun n=>F n x i j) atTop (𝓝 (B x i j)))
    (d : ∀ i j k,Tendsto (fun n=>chartPartial (fun y=>F n y i j) x k)
      atTop (𝓝 (chartPartial (fun y=>B y i j) x k)))
    (ds : ∀ i j k,Tendsto (fun n=>chartPartial (fun y=>hodgeTwo (g n) (F n) y i j) x k)
      atTop (𝓝 (chartPartial (fun y=>hodgeTwo G B y i j) x k)))
    (law : ∀ᶠ n in atTop,EinsteinMaxwellAt (g n) (F n) x) :
    EinsteinMaxwellAt G B x := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have R := actualNH_same_true_Ricci_passes_with_connection_jets g G x Γ D i j
    have T := (actualNH_same_true_stress_passes_with_original_raised_slots g F G B x r q b i j).const_mul (2:ℝ)
    exact tendsto_nhds_unique R (T.congr' (law.mono (fun n H=>(H.1 i j).symm)))
  · intro i j k
    have L : Tendsto (fun n=>exteriorDerivative (F n) x i j k) atTop
        (𝓝 (exteriorDerivative B x i j k)) :=
      ((d j k i).add (d k i j)).add (d i j k)
    have N : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact tendsto_nhds_unique L (N.congr' (law.mono (fun n H=>(H.2.1 i j k).symm)))
  · intro i j k
    have L : Tendsto (fun n=>exteriorDerivative (hodgeTwo (g n) (F n)) x i j k) atTop
        (𝓝 (exteriorDerivative (hodgeTwo G B) x i j k)) :=
      ((ds j k i).add (ds k i j)).add (ds i j k)
    have N : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact tendsto_nhds_unique L (N.congr' (law.mono (fun n H=>(H.2.2 i j k).symm)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_true_Ricci_passes_with_connection_jets
#print axioms EMClassification.Tod4.actualNH_same_true_stress_passes_with_original_raised_slots
#print axioms EMClassification.Tod4.actualNH_same_original_Einstein_Maxwell_closes_through_physical_jet_limits
