import TuzaGeneral.ClusterTheory

/-!
# Kernel-Decided (`by decide`) Cluster Reduction Certificates (`[propext]` only, 0 `native_decide`)

Provides a zero-bitwise Boolean checker `checkClusterCert n edges core P F` for
`general_cluster_reducibility` and certifies directly inside Lean 4.36.0's kernel:
- `W_4` at `d = 5` (Full-Link Clearing `|P| = 4, |F| = 8`),
- `K_6 - 2e` at `d = 6` (`|P| = 5, |F| = 10`),
- All 3 canonical `(5, 5)` pairs, the 1 `(5, 6)` pair, and all 4 `(6, 6)` pairs,
- All 4 overlap configurations of the 3-vertex `(7, 5, 7)` cluster `{G1244, K_5 - e, G1244}`.
-/

namespace TuzaGeneral.SmallCerts

def normEdge (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

def hasE (edges : List (Nat × Nat)) (a b : Nat) : Bool :=
  edges.contains (normEdge a b)

def triE (t : Nat × Nat × Nat) : List (Nat × Nat) :=
  let (a, b, c) := t
  [normEdge a b, normEdge a c, normEdge b c]

def allDistinctEdges : List (Nat × Nat) → Bool
  | [] => true
  | e :: rest => !(rest.contains e) && allDistinctEdges rest

def checkAllTrisHit (n : Nat) (edges Pedges F : List (Nat × Nat)) : Bool :=
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      if u < v && hasE edges u v then
        (List.range n).all fun w =>
          if v < w && hasE edges u w && hasE edges v w then
            let e1 := (u, v); let e2 := (u, w); let e3 := (v, w)
            let touches := Pedges.contains e1 || Pedges.contains e2 || Pedges.contains e3
            !touches || F.contains e1 || F.contains e2 || F.contains e3
          else true
      else true

def checkClusterCert (n : Nat) (edges : List (Nat × Nat)) (core : List Nat)
    (P : List (Nat × Nat × Nat)) (F : List (Nat × Nat)) : Bool :=
  let Pedges := P.flatMap triE
  let Fnorm := F.map (fun (a, b) => normEdge a b)
  let Enorm := edges.map (fun (a, b) => normEdge a b)
  (P.length ≥ 1) &&
  (Fnorm.length ≤ 2 * P.length) &&
  (Fnorm.all (fun e => Enorm.contains e)) &&
  (Pedges.all (fun e => Enorm.contains e)) &&
  allDistinctEdges Pedges &&
  (Pedges.all (fun (u, v) => core.contains u || core.contains v || Fnorm.contains (u, v))) &&
  checkAllTrisHit n Enorm Pedges Fnorm

theorem cert_d5_G50 : checkClusterCert 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]
    [0]
    [(0, 1, 4), (0, 2, 3), (1, 2, 5), (3, 4, 5)]
    [(1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] = true := by decide

theorem cert_d6_G206 : checkClusterCert 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]
    [0]
    [(0, 1, 4), (0, 2, 6), (0, 3, 5), (1, 2, 3), (1, 5, 6)]
    [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (3, 5), (5, 6)] = true := by decide

theorem cert_pair_5_5_0 : checkClusterCert 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)]
    [0, 1]
    [(0, 1, 4), (0, 2, 6), (1, 3, 5)]
    [(0, 3), (0, 4), (1, 2), (1, 4), (2, 6), (3, 5)] = true := by decide

theorem cert_pair_5_5_1 : checkClusterCert 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
    [0, 1]
    [(0, 1, 3), (3, 4, 5)]
    [(0, 1), (3, 4), (3, 5), (4, 5)] = true := by decide

theorem cert_pair_5_5_2 : checkClusterCert 6
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
    [0, 1]
    [(0, 1, 4), (0, 2, 5), (1, 3, 5)]
    [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5)] = true := by decide

theorem cert_pair_5_6_0 : checkClusterCert 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
    [0, 1]
    [(0, 1, 4), (0, 2, 3), (0, 5, 6), (1, 2, 5)]
    [(0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (5, 6)] = true := by decide

theorem cert_pair_6_6_0 : checkClusterCert 8
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]
    [0, 1]
    [(0, 1, 3), (0, 2, 5), (1, 2, 6), (1, 4, 5)]
    [(0, 1), (0, 3), (0, 7), (1, 3), (1, 6), (2, 5), (2, 6), (4, 5)] = true := by decide

theorem cert_pair_6_6_1 : checkClusterCert 8
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]
    [0, 1]
    [(0, 1, 5), (0, 3, 4), (1, 2, 3), (1, 4, 6), (2, 4, 5)]
    [(0, 1), (0, 7), (1, 6), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (4, 6)] = true := by decide

theorem cert_pair_6_6_2 : checkClusterCert 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
    [0, 1]
    [(0, 1, 6), (0, 2, 3), (1, 2, 5), (1, 3, 4)]
    [(0, 1), (0, 3), (0, 6), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4)] = true := by decide

theorem cert_pair_6_6_3 : checkClusterCert 7
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
    [0, 1]
    [(0, 1, 2), (0, 3, 5), (0, 4, 6), (1, 4, 5), (2, 3, 4)]
    [(0, 1), (0, 6), (1, 6), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (4, 6)] = true := by decide

theorem cert_triple_757_ov0 : checkClusterCert 12
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 7), (6, 8), (7, 8), (9, 10), (9, 11), (10, 11)]
    [0, 1, 2]
    [(0, 2, 3), (0, 4, 5), (1, 3, 4), (1, 5, 7), (1, 6, 8), (2, 4, 10), (2, 5, 9), (3, 5, 10)]
    [(0, 2), (1, 3), (1, 4), (1, 5), (1, 7), (2, 9), (2, 11), (3, 4), (3, 5), (3, 10), (4, 5), (4, 10), (5, 7), (5, 9), (5, 10), (6, 8)] = true := by decide

theorem cert_triple_757_ov1 : checkClusterCert 11
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (6, 10), (7, 8), (9, 10)]
    [0, 1, 2]
    [(0, 2, 4), (0, 3, 5), (1, 3, 4), (1, 5, 6), (1, 7, 8), (2, 3, 6), (2, 5, 10)]
    [(0, 1), (0, 2), (1, 7), (1, 8), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6), (5, 10), (7, 8)] = true := by decide

theorem cert_triple_757_ov2 : checkClusterCert 10
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9)]
    [0, 1, 2]
    [(0, 1, 4), (0, 2, 3), (1, 3, 5), (1, 6, 7), (2, 4, 7), (2, 5, 6)]
    [(0, 4), (1, 3), (1, 5), (1, 8), (2, 3), (2, 5), (2, 9), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] = true := by decide

theorem cert_triple_757_ov3 : checkClusterCert 9
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [0, 1, 2]
    [(0, 1, 5), (0, 2, 4), (1, 3, 7), (1, 4, 6), (2, 3, 5), (4, 7, 8)]
    [(0, 4), (1, 3), (1, 5), (1, 6), (2, 3), (2, 5), (3, 5), (3, 7), (4, 6), (4, 7), (4, 8), (7, 8)] = true := by decide

end TuzaGeneral.SmallCerts
