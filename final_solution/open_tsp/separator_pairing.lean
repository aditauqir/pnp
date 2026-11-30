import Std

/-!
Finite witness for the boundary-state issue in separator dynamic programming.
All four boundary vertices have degree one on either side, but the two
pairings behave differently when glued to the same second-side pairing.
-/

abbrev Edge := Nat × Nat

def pairA : List Edge := [(0, 1), (2, 3)]
def pairB : List Edge := [(0, 2), (1, 3)]

def incidentCount (edges : List Edge) (v : Nat) : Nat :=
  edges.foldl
    (fun count edge => if edge.1 == v || edge.2 == v then count + 1 else count) 0

theorem pairA_has_one_incidence_per_boundary_vertex :
    (List.range 4).all (fun v => incidentCount pairA v == 1) = true := by
  decide

theorem pairB_has_one_incidence_per_boundary_vertex :
    (List.range 4).all (fun v => incidentCount pairB v == 1) = true := by
  decide

def hasUndirectedEdge (edges : List Edge) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

def reachableWithinThree (edges : List Edge) (u v : Nat) : Bool :=
  (u == v) || hasUndirectedEdge edges u v ||
    (List.range 4).any (fun x =>
      hasUndirectedEdge edges u x && hasUndirectedEdge edges x v) ||
    (List.range 4).any (fun x =>
      (List.range 4).any (fun y =>
        hasUndirectedEdge edges u x && hasUndirectedEdge edges x y &&
          hasUndirectedEdge edges y v))

def glue (left right : List Edge) : List Edge := left ++ right

theorem pairA_glued_to_pairB_is_connected_from_0_to_2 :
    reachableWithinThree (glue pairA pairB) 0 2 = true := by
  decide

theorem pairB_glued_to_pairB_is_not_connected_from_0_to_1 :
    reachableWithinThree (glue pairB pairB) 0 1 = false := by
  decide
